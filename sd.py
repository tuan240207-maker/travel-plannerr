"""
Travel Planner - Ứng dụng lên kế hoạch du lịch
Chạy: streamlit run app.py
"""
from reportlab.lib import colors
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import (
    KeepTogether, SimpleDocTemplate, Paragraph, Spacer, Table, TableStyle
)
from reportlab.graphics.shapes import Drawing, PolyLine, Rect
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from xml.sax.saxutils import escape as xml_escape
import altair as alt
import hashlib
import hmac
import importlib.util
import secrets
import shutil
import subprocess
import tempfile
import threading
import unicodedata
import zipfile
import html
import streamlit as st
import base64
import json
import math
import os
import pydeck as pdk
import re
import random
import requests
import uuid
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from functools import partial
from datetime import datetime, date, timedelta, timezone
from io import BytesIO
from urllib.parse import quote_plus, urlencode
from PIL import Image, ImageDraw, ImageFilter, ImageFont, ImageOps

# PDF
try:
    from reportlab.lib.pagesizes import A4
    from reportlab.pdfgen import canvas
    from reportlab.lib.units import cm
    from reportlab.pdfbase import pdfmetrics
    from reportlab.pdfbase.ttfonts import TTFont
    HAS_REPORTLAB = True
except ImportError:
    HAS_REPORTLAB = False

st.set_page_config(page_title="Travel Planner", page_icon="✈️", layout="wide")

DATA_FILE = "travel_data.json"

# ==================== DATA ====================
PAGE_ACCOUNT = "👤 Tài khoản"

# ==================== LƯU DỮ LIỆU ====================
# Có 2 cách lưu:
#  - Trên máy của mình: không cần cài gì thêm, mọi thứ nằm trong tệp cạnh ứng dụng.
#  - Trên web: khi mục Secrets của Streamlit có DATABASE_URL thì ứng dụng bật phần tài khoản,
#    mỗi người đăng nhập chỉ thấy dữ liệu của mình, và dữ liệu nằm trong cơ sở dữ liệu Postgres.
# Không bao giờ ghi DATABASE_URL vào tệp này, vì ai có nó cũng đọc được dữ liệu của mọi người.
PASSPORT_FILE = "ho_chieu.json"
PHOTO_DIR = "anh_ky_niem"
MAX_PHOTOS = 6            # số ảnh trong mỗi kỷ niệm
MAX_ACCOUNT_PHOTOS = 60   # số ảnh của mỗi tài khoản, để không đầy chỗ lưu miễn phí
PHOTO_SIDE = 1280         # ảnh được thu nhỏ về tối đa ngần này điểm ảnh mỗi cạnh
# Video trong kỷ niệm: mỗi kỷ niệm 1 video, được cắt ngắn và nén lại để không đầy chỗ lưu miễn phí
CLIP_SECONDS = 30
CLIP_SIDE = 854           # cạnh dài của video sau khi nén
CLIP_MAX_BYTES = 6_000_000
MAX_ACCOUNT_CLIPS = 8     # số video của mỗi tài khoản
CLIP_TYPES = {"mp4": "mov", "mov": "mov", "m4v": "mov", "3gp": "mov", "webm": "matroska"}  # đuôi tệp: cách đọc
LOGIN_COOKIE = "travel_planner_login"
LOGIN_DAYS = 30


class StorageError(Exception):
    """Không đọc hoặc ghi được cơ sở dữ liệu."""


def _database_url():
    try:
        text = str(st.secrets.get("DATABASE_URL", ""))
    except Exception:  # máy không có tệp secrets.toml
        return ""
    found = re.search(r"postgres(?:ql)?://[^\s'\"]+", text)
    return found.group(0) if found else ""


DATABASE_URL = _database_url()

TABLES = """
CREATE TABLE IF NOT EXISTS tp_users (
    id uuid PRIMARY KEY, name text UNIQUE NOT NULL, display text NOT NULL,
    password text NOT NULL, recovery text NOT NULL,
    fails integer NOT NULL DEFAULT 0, locked_until timestamptz, created timestamptz NOT NULL DEFAULT now());
CREATE TABLE IF NOT EXISTS tp_data (
    user_id uuid REFERENCES tp_users(id) ON DELETE CASCADE, kind text NOT NULL, body jsonb NOT NULL,
    version integer NOT NULL DEFAULT 1, updated timestamptz NOT NULL DEFAULT now(), PRIMARY KEY (user_id, kind));
CREATE TABLE IF NOT EXISTS tp_photos (
    id uuid PRIMARY KEY, user_id uuid NOT NULL REFERENCES tp_users(id) ON DELETE CASCADE,
    body bytea NOT NULL, created timestamptz NOT NULL DEFAULT now());
CREATE INDEX IF NOT EXISTS tp_photos_user ON tp_photos (user_id);
CREATE TABLE IF NOT EXISTS tp_logins (
    token text PRIMARY KEY, user_id uuid NOT NULL REFERENCES tp_users(id) ON DELETE CASCADE, expires timestamptz NOT NULL);
"""


@st.cache_resource(show_spinner="Đang mở nơi lưu dữ liệu...")
def _database(url):
    from psycopg_pool import ConnectionPool
    pool = ConnectionPool(url, min_size=0, max_size=5, max_idle=120, timeout=20, open=True,
                          check=ConnectionPool.check_connection,
                          kwargs={"prepare_threshold": None, "connect_timeout": 15})
    try:
        with pool.connection() as conn:
            conn.execute(TABLES)
    except Exception:
        pool.close()
        raise
    return pool


@contextmanager
def _db():
    """Một lần làm việc với cơ sở dữ liệu; xong hết mới ghi, có lỗi thì bỏ hết."""
    try:
        import psycopg
        from psycopg_pool import PoolTimeout
    except ImportError as error:
        raise StorageError("Thiếu thư viện psycopg, hãy xem lại tệp requirements.txt.") from error
    try:
        with _database(DATABASE_URL).connection() as conn:
            yield conn
    except (psycopg.Error, PoolTimeout) as error:
        print("Lỗi cơ sở dữ liệu:", type(error).__name__)  # không in nội dung, để không lộ mật khẩu kết nối
        raise StorageError("Hiện không kết nối được nơi lưu dữ liệu. Bạn thử lại sau ít phút.") from error


def current_user():
    """Người đang đăng nhập: {"id", "name"}, hoặc None."""
    return st.session_state.get("user") if DATABASE_URL else None


def _read_json(path, empty):
    if os.path.exists(path):
        try:
            with open(path, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            return empty
    return empty


def _write_json(path, body):
    # Ghi ra tệp tạm rồi mới thay, để mất điện giữa chừng không hỏng tệp cũ
    with open(path + ".tmp", "w", encoding="utf-8") as f:
        json.dump(body, f, ensure_ascii=False, indent=2)
    os.replace(path + ".tmp", path)


def _load(kind, path, empty):
    if not DATABASE_URL:
        return _read_json(path, empty)
    store = st.session_state.setdefault("store", {})
    if kind not in store:
        body, version = empty, 0
        user = current_user()
        if user:
            with _db() as conn:
                row = conn.execute("SELECT body, version FROM tp_data WHERE user_id = %s AND kind = %s",
                                   (user["id"], kind)).fetchone()
            if row:
                body, version = row
        store[kind] = {"body": body, "version": version}
    return store[kind]["body"]


def _save(kind, path, body):
    if not DATABASE_URL:
        _write_json(path, body)
        return
    entry = st.session_state.setdefault("store", {}).setdefault(kind, {"version": 0})
    entry["body"] = body
    user = current_user()
    if not user:
        return
    text = json.dumps(body, ensure_ascii=False)
    try:
        with _db() as conn:
            if entry["version"]:
                row = conn.execute(
                    "UPDATE tp_data SET body = %s, version = version + 1, updated = now() "
                    "WHERE user_id = %s AND kind = %s AND version = %s RETURNING version",
                    (text, user["id"], kind, entry["version"])).fetchone()
            else:
                row = conn.execute(
                    "INSERT INTO tp_data (user_id, kind, body) VALUES (%s, %s, %s) "
                    "ON CONFLICT DO NOTHING RETURNING version", (user["id"], kind, text)).fetchone()
        st.session_state.pop("save_error", None)
        if row:
            entry["version"] = row[0]
        else:
            # Dữ liệu vừa được sửa ở máy khác: lấy bản mới nhất, không ghi đè lên
            del st.session_state["store"][kind]
            st.session_state["save_notice"] = ("Tài khoản này vừa được sửa ở một máy khác, nên thay đổi "
                                               "gần nhất của bạn chưa được lưu. Bạn làm lại thay đổi đó nhé.")
    except StorageError as error:
        st.session_state["save_error"] = str(error)


def load_data():
    return _load("trips", DATA_FILE, {"trips": []})


def save_data(data):
    _save("trips", DATA_FILE, data)


def load_passport():
    passport = _load("passport", PASSPORT_FILE, {"stamps": {}, "memories": []})
    passport.setdefault("stamps", {})
    passport.setdefault("memories", [])
    return passport


def save_passport(passport):
    _save("passport", PASSPORT_FILE, passport)


# ----- Ảnh kỷ niệm -----
def shrink_photo(raw):
    """Thu nhỏ ảnh và bỏ thông tin kèm theo (như nơi chụp); trả về None nếu không phải ảnh."""
    try:
        with Image.open(BytesIO(raw)) as picture:
            if picture.width * picture.height > 80_000_000:
                return None
            picture.draft("RGB", (PHOTO_SIDE * 2, PHOTO_SIDE * 2))
            picture = ImageOps.exif_transpose(picture).convert("RGB")
            picture.thumbnail((PHOTO_SIDE, PHOTO_SIDE))
            out = BytesIO()
            picture.save(out, "JPEG", quality=80, optimize=True)
            return out.getvalue()
    except Exception:
        return None


def _photo_path(photo_id, tail="jpg"):
    return os.path.join(PHOTO_DIR, f"{uuid.UUID(str(photo_id))}.{tail}")


def add_photo(body, photo_id=None, tail="jpg"):
    """Lưu một ảnh, hoặc một video khi tail là "mp4"; trả về mã của tệp."""
    photo_id = str(uuid.UUID(photo_id)) if photo_id else str(uuid.uuid4())
    if not DATABASE_URL:
        os.makedirs(PHOTO_DIR, exist_ok=True)
        with open(_photo_path(photo_id, tail), "wb") as f:
            f.write(body)
        return photo_id
    user = current_user()
    if not user:
        st.session_state.setdefault("guest_photos", {})[photo_id] = body
        return photo_id
    with _db() as conn:
        # Mã ảnh lấy từ tệp sao lưu có thể đã nằm ở tài khoản khác, khi đó tạo mã mới
        if conn.execute("SELECT 1 FROM tp_photos WHERE id = %s", (photo_id,)).fetchone():
            photo_id = str(uuid.uuid4())
        conn.execute("INSERT INTO tp_photos (id, user_id, body) VALUES (%s, %s, %s)", (photo_id, user["id"], body))
    return photo_id


def _account_file(user_id, photo_id):
    with _db() as conn:
        row = conn.execute("SELECT body FROM tp_photos WHERE id = %s AND user_id = %s",
                           (photo_id, user_id)).fetchone()
    return bytes(row[0]) if row else None


@st.cache_data(max_entries=150, show_spinner=False)
def _account_photo(user_id, photo_id):
    return _account_file(user_id, photo_id)


@st.cache_data(max_entries=10, show_spinner=False)
def _account_clip(user_id, clip_id):
    """Video nặng hơn ảnh nhiều, nên chỉ giữ sẵn vài cái trong bộ nhớ."""
    return _account_file(user_id, clip_id)


def read_photo(photo_id, tail="jpg"):
    try:
        if not DATABASE_URL:
            with open(_photo_path(photo_id, tail), "rb") as f:
                return f.read()
        user = current_user()
        if not user:
            return st.session_state.get("guest_photos", {}).get(photo_id)
        return (_account_photo if tail == "jpg" else _account_clip)(user["id"], str(uuid.UUID(str(photo_id))))
    except (OSError, ValueError, StorageError):
        return None


def delete_photos(photo_ids):
    for photo_id in photo_ids:
        try:
            if not DATABASE_URL:
                for path in (_photo_path(photo_id), _photo_path(photo_id, "mp4")):
                    if os.path.exists(path):
                        os.remove(path)
            elif not current_user():
                st.session_state.get("guest_photos", {}).pop(photo_id, None)
            else:
                with _db() as conn:
                    conn.execute("DELETE FROM tp_photos WHERE id = %s AND user_id = %s",
                                 (photo_id, current_user()["id"]))
        except (OSError, ValueError, StorageError):
            pass  # ảnh còn sót lại không ảnh hưởng gì


def photo_room(passport):
    """Còn thêm được bao nhiêu ảnh nữa."""
    used = sum(len(m.get("photos", [])) for m in passport["memories"])
    return max(0, MAX_ACCOUNT_PHOTOS - used) if DATABASE_URL else 10_000


def clip_room(passport):
    """Còn thêm được bao nhiêu video nữa."""
    used = sum(bool(m.get("video")) for m in passport["memories"])
    return max(0, MAX_ACCOUNT_CLIPS - used) if DATABASE_URL else 10_000


def can_make_video():
    return importlib.util.find_spec("imageio_ffmpeg") is not None


def shrink_clip(file, name, start=0):
    """Lấy tối đa 30 giây từ giây thứ start, nén thành MP4 nhỏ và bỏ thông tin kèm theo (như nơi quay).
    Trả về (nội dung, số giây), hoặc None nếu không đọc được."""
    import imageio_ffmpeg
    kind = CLIP_TYPES.get(name.rsplit(".", 1)[-1].lower())
    if not kind:
        return None
    program = imageio_ffmpeg.get_ffmpeg_exe()
    quiet = {"stdin": subprocess.DEVNULL, "creationflags": getattr(subprocess, "CREATE_NO_WINDOW", 0)}
    with tempfile.TemporaryDirectory() as folder:
        source, target = os.path.join(folder, "goc"), os.path.join(folder, "video.mp4")
        file.seek(0)
        with open(source, "wb") as f:
            shutil.copyfileobj(file, f)
        # Chỉ đọc đúng loại video đã cho phép và chỉ đọc tệp trên máy
        command = [program, "-y", "-loglevel", "error", "-threads", "2", "-protocol_whitelist", "file", "-f", kind,
                   "-ss", str(start), "-i", source, "-t", str(CLIP_SECONDS), "-map", "0:v:0", "-map", "0:a:0?",
                   "-map_metadata", "-1", "-map_chapters", "-1",
                   "-vf", f"scale='if(gt(iw,ih),min({CLIP_SIDE},iw),-2)':'if(gt(iw,ih),-2,min({CLIP_SIDE},ih))',"
                          "crop=trunc(iw/2)*2:trunc(ih/2)*2,format=yuv420p",
                   "-fpsmax", "30", "-c:v", "libx264", "-preset", "veryfast", "-crf", "27", "-maxrate", "900k",
                   "-bufsize", "1800k", "-threads", "2", "-c:a", "aac", "-b:a", "64k", "-ac", "2",
                   "-movflags", "+faststart", target]
        try:
            done = subprocess.run(command, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=300, **quiet)
            if done.returncode or not os.path.exists(target):
                print("Lỗi nén video:", done.stderr.decode("utf-8", "replace")[-400:])
                return None
            about = subprocess.run([program, "-i", target], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                                   timeout=30, **quiet).stderr.decode("utf-8", "replace")
        except (OSError, subprocess.TimeoutExpired):
            return None
        length = re.search(r"Duration: (\d+):(\d+):([\d.]+)", about)
        seconds = round(int(length[1]) * 3600 + int(length[2]) * 60 + float(length[3])) if length else 0
        with open(target, "rb") as f:
            body = f.read()
    return (body, max(1, seconds)) if length and "Video:" in about and is_clip(body) else None


def is_clip(body):
    return bool(body) and len(body) <= CLIP_MAX_BYTES and body[4:8] == b"ftyp"


# ----- Tài khoản -----
def _hash_secret(secret):
    salt = secrets.token_bytes(16)
    digest = hashlib.scrypt(secret.encode("utf-8"), salt=salt, n=2 ** 14, r=8, p=1)
    return f"{salt.hex()}${digest.hex()}"


def _check_secret(secret, saved):
    salt, digest = saved.split("$")
    made = hashlib.scrypt(secret.encode("utf-8"), salt=bytes.fromhex(salt), n=2 ** 14, r=8, p=1)
    return hmac.compare_digest(made.hex(), digest)


NOBODY = "00" * 16 + "$" + "00" * 64  # để tên sai cũng tốn thời gian như mật khẩu sai


def _user_key(name):
    return unicodedata.normalize("NFC", name.strip()).lower()


def _new_recovery():
    letters = "ABCDEFGHJKMNPQRSTUVWXYZ23456789"  # bỏ các chữ dễ nhìn nhầm
    return "-".join("".join(secrets.choice(letters) for _ in range(4)) for _ in range(4))


def _tidy_recovery(code):
    return re.sub(r"[^A-Z0-9]", "", code.upper())


def account_problem(name, password, again):
    """Lý do chưa tạo được tài khoản, hoặc None."""
    if not re.fullmatch(r"[\w.-]{3,30}", name.strip()):
        return "Tên đăng nhập dài 3 đến 30 ký tự, chỉ gồm chữ, số, dấu chấm, gạch ngang hoặc gạch dưới."
    return password_problem(password, again)


def password_problem(password, again):
    if len(password) < 8:
        return "Mật khẩu cần ít nhất 8 ký tự."
    if len(password) > 200:
        return "Mật khẩu dài quá."
    if password != again:
        return "Hai ô mật khẩu chưa giống nhau."
    return None


def register(name, password):
    """Tạo tài khoản; trả về (người dùng, mã khôi phục), hoặc (None, None) khi tên đã có người dùng."""
    recovery = _new_recovery()
    user = {"id": str(uuid.uuid4()), "name": name.strip()}
    with _db() as conn:
        made = conn.execute(
            "INSERT INTO tp_users (id, name, display, password, recovery) VALUES (%s, %s, %s, %s, %s) "
            "ON CONFLICT (name) DO NOTHING RETURNING id",
            (user["id"], _user_key(name), user["name"], _hash_secret(password),
             _hash_secret(_tidy_recovery(recovery)))).fetchone()
    return (user, recovery) if made else (None, None)


def _verify(name, secret, column):
    """Kiểm tra mật khẩu hoặc mã khôi phục. Sai 5 lần thì khóa 10 phút. Trả về (người dùng, lỗi)."""
    wrong = "Tên đăng nhập hoặc mật khẩu chưa đúng." if column == "password" else "Tên đăng nhập hoặc mã khôi phục chưa đúng."
    with _db() as conn:
        # Cộng trước một lần sai rồi mới kiểm tra, để thử nhiều lần cùng lúc cũng bị đếm đủ
        row = conn.execute(
            "UPDATE tp_users SET fails = CASE WHEN fails >= 5 THEN 1 ELSE fails + 1 END, "
            "locked_until = CASE WHEN fails = 4 THEN now() + interval '10 minutes' ELSE locked_until END "
            "WHERE name = %s AND (locked_until IS NULL OR locked_until < now()) "
            "RETURNING id, display, password, recovery", (_user_key(name),)).fetchone()
        known = row or conn.execute("SELECT 1 FROM tp_users WHERE name = %s", (_user_key(name),)).fetchone()
    if not row:
        _check_secret(secret[:200], NOBODY)
        return None, "Bạn đã nhập sai nhiều lần. Hãy đợi 10 phút rồi thử lại." if known else wrong
    if not _check_secret(secret[:200], row[2] if column == "password" else row[3]):
        return None, wrong
    with _db() as conn:
        conn.execute("UPDATE tp_users SET fails = 0, locked_until = NULL WHERE id = %s", (row[0],))
    return {"id": str(row[0]), "name": row[1]}, None


def set_password(user_id, password, new_recovery=False):
    """Đổi mật khẩu và đăng xuất ở mọi máy khác; có thể tạo luôn mã khôi phục mới."""
    recovery = _new_recovery() if new_recovery else None
    with _db() as conn:
        conn.execute("UPDATE tp_users SET password = %s WHERE id = %s", (_hash_secret(password), user_id))
        if recovery:
            conn.execute("UPDATE tp_users SET recovery = %s WHERE id = %s",
                         (_hash_secret(_tidy_recovery(recovery)), user_id))
        conn.execute("DELETE FROM tp_logins WHERE user_id = %s", (user_id,))
    return recovery


def _token_key(token):
    return hashlib.sha256(token.encode("utf-8")).hexdigest()


def start_login(user, remember):
    """Đăng nhập trong phiên này; những gì làm lúc chưa đăng nhập được đưa vào tài khoản."""
    guest = {"trips": load_data(), "passport": load_passport(),
             "photos": dict(st.session_state.get("guest_photos", {}))} if not current_user() else None
    recovery = st.session_state.get("new_recovery")
    for key in list(st.session_state):
        if key != "nav_page":
            del st.session_state[key]
    st.session_state["user"] = user
    if recovery:
        st.session_state["new_recovery"] = recovery
    if guest:
        merge_into_current(guest["trips"], guest["passport"], guest["photos"].get, guest["photos"].get)
    if remember:
        token = secrets.token_urlsafe(32)
        with _db() as conn:
            conn.execute("DELETE FROM tp_logins WHERE expires < now()")
            conn.execute("INSERT INTO tp_logins (token, user_id, expires) VALUES (%s, %s, now() + %s * interval '1 day')",
                         (_token_key(token), user["id"], LOGIN_DAYS))
        st.session_state["login_token"] = token
        st.session_state["cookie"] = (token, LOGIN_DAYS * 86400)


def _login_token():
    if st.session_state.get("login_token"):
        return st.session_state["login_token"]
    try:
        token = st.context.cookies.get(LOGIN_COOKIE)
        return token if isinstance(token, str) else None
    except Exception:
        return None


def resume_login():
    """Mở lại trang thì nhận ra người đã chọn ghi nhớ đăng nhập."""
    if not DATABASE_URL or current_user() or st.session_state.get("login_checked"):
        return
    st.session_state["login_checked"] = True
    token = _login_token()
    if not token:
        return
    try:
        with _db() as conn:
            row = conn.execute("SELECT u.id, u.display FROM tp_logins l JOIN tp_users u ON u.id = l.user_id "
                               "WHERE l.token = %s AND l.expires > now()", (_token_key(token),)).fetchone()
        if row:
            st.session_state["user"] = {"id": str(row[0]), "name": row[1]}
            st.session_state["login_token"] = token
    except StorageError as error:
        st.session_state["login_checked"] = False
        st.session_state["save_error"] = str(error)


def end_login(leave=True):
    token = _login_token()
    if token:
        try:
            with _db() as conn:
                conn.execute("DELETE FROM tp_logins WHERE token = %s", (_token_key(token),))
        except StorageError:
            pass
    st.session_state.clear()
    st.session_state["login_checked"] = True
    st.session_state["cookie"] = ("", 0)
    if leave:
        st.session_state["nav_page"] = PAGE_ACCOUNT


def cookie_frame():
    """Ghi hoặc xóa cookie ghi nhớ đăng nhập trong trình duyệt."""
    if "cookie" not in st.session_state:
        return
    token, age = st.session_state["cookie"]
    script = (f"<script>document.cookie = '{LOGIN_COOKIE}={token}; Max-Age={age}; Path=/; SameSite=Lax'"
              " + (location.protocol === 'http:' || document.referrer.startsWith('http:') ? '' : '; Secure');</script>")
    if hasattr(st, "iframe"):
        st.iframe(script, height=1)
    else:
        import streamlit.components.v1 as components
        components.html(script, height=0)


# ----- Gộp và sao lưu -----
def _is_day(text):
    try:
        datetime.strptime(str(text), "%Y-%m-%d")
        return True
    except ValueError:
        return False


def _good_trip(trip):
    return (isinstance(trip, dict) and all(isinstance(trip.get(k), str) and trip[k] for k in ("id", "name", "destination"))
            and _is_day(trip.get("start_date")) and _is_day(trip.get("end_date")) and trip["start_date"] <= trip["end_date"]
            and isinstance(trip.get("schedule", {}), dict)
            and all(_is_day(day) and isinstance(rows, list) and all(isinstance(a, dict) for a in rows)
                    for day, rows in trip.get("schedule", {}).items()))


def merge_into_current(trips, passport, photo_of, clip_of):
    """Thêm chuyến đi, con dấu và kỷ niệm vào dữ liệu đang có; cái nào có rồi thì giữ nguyên.
    photo_of(mã ảnh) và clip_of(mã video) trả về nội dung tệp. Trả về (số chuyến, số con dấu, số kỷ niệm) đã thêm."""
    data, mine = load_data(), load_passport()
    known = {t.get("id") for t in data["trips"]}
    new_trips = [t for t in (trips or {}).get("trips", []) if _good_trip(t) and t["id"] not in known]
    data["trips"].extend(new_trips)
    stamps = 0
    for province, day in (passport or {}).get("stamps", {}).items():
        if province in DESTINATIONS and _is_day(day) and province not in mine["stamps"]:
            mine["stamps"][province] = day
            stamps += 1
    known, added = {m["id"] for m in mine["memories"]}, 0
    for memory in (passport or {}).get("memories", []):
        if (not isinstance(memory, dict) or memory.get("province") not in DESTINATIONS
                or not _is_day(memory.get("date")) or str(memory.get("id")) in known):
            continue
        photos = []
        for photo_id in list(memory.get("photos") or [])[:MAX_PHOTOS]:
            body = photo_of(photo_id)
            if body and photo_room(mine) > len(photos):
                try:
                    photos.append(add_photo(body, str(photo_id)))
                except ValueError:
                    continue
        clip, video = memory.get("video"), None
        if isinstance(clip, dict) and clip_room(mine):
            body = clip_of(clip.get("id"))
            if is_clip(body):
                try:
                    video = {"id": add_photo(body, str(clip["id"]), "mp4"), "seconds": int(clip.get("seconds") or 0)}
                except (ValueError, TypeError):
                    video = None
        mine["memories"].append({
            "id": str(memory.get("id") or uuid.uuid4()), "province": memory["province"], "date": memory["date"],
            "photos": photos, "video": video, **{k: str(memory.get(k) or "") for k in ("place", "text", "trip", "created")}})
        mine["stamps"].setdefault(memory["province"], memory["date"])
        added += 1
    if new_trips:
        save_data(data)
    if stamps or added:
        save_passport(mine)
    return len(new_trips), stamps, added


def make_backup():
    passport, out = load_passport(), BytesIO()
    with zipfile.ZipFile(out, "w", zipfile.ZIP_STORED) as pack:
        pack.writestr("chuyen_di.json", json.dumps(load_data(), ensure_ascii=False, indent=2))
        pack.writestr("ho_chieu.json", json.dumps(passport, ensure_ascii=False, indent=2))
        for memory in passport["memories"]:
            for photo_id in memory.get("photos", []):
                body = read_photo(photo_id)
                if body:
                    pack.writestr(f"anh/{photo_id}.jpg", body)
            clip = memory.get("video")
            body = read_photo(clip["id"], "mp4") if clip else None
            if body:
                pack.writestr(f"video/{clip['id']}.mp4", body)
    return out.getvalue()


def restore_backup(file):
    """Đọc tệp sao lưu và gộp vào dữ liệu đang có; tệp hỏng thì báo ValueError."""
    try:
        with zipfile.ZipFile(file) as pack:
            if sum(info.file_size for info in pack.infolist()) > 300_000_000:
                raise ValueError
            names = set(pack.namelist())
            trips = json.loads(pack.read("chuyen_di.json"))
            passport = json.loads(pack.read("ho_chieu.json"))
            if not (isinstance(trips, dict) and isinstance(trips.get("trips"), list) and isinstance(passport, dict)
                    and isinstance(passport.get("stamps"), dict) and isinstance(passport.get("memories"), list)):
                raise ValueError
            return merge_into_current(
                trips, passport,
                lambda photo_id: shrink_photo(pack.read(f"anh/{photo_id}.jpg")) if f"anh/{photo_id}.jpg" in names else None,
                lambda clip_id: pack.read(f"video/{clip_id}.mp4") if f"video/{clip_id}.mp4" in names else None)
    except (zipfile.BadZipFile, KeyError, ValueError, TypeError, AttributeError) as error:
        raise ValueError("Tệp này không phải tệp sao lưu của Travel Planner.") from error


def time_to_min(t):
    h, m = map(int, t.split(":"))
    return h * 60 + m

def has_conflict(activities, new_start, new_end, exclude_id=None):
    ns, ne = time_to_min(new_start), time_to_min(new_end)
    for a in activities:
        if exclude_id is not None and a.get("id") == exclude_id:
            continue
        # Hoạt động nhập tay chỉ có "time", không có giờ kết thúc
        start = a.get("start_time") or a.get("time")
        if not start:
            continue
        s = time_to_min(start)
        if a.get("end_time"):
            e = time_to_min(a["end_time"])
        else:
            e = s + 1
        if ns < e and ne > s:
            return True
    return False

def get_trip_days(trip):
    start = datetime.strptime(trip["start_date"], "%Y-%m-%d").date()
    end = datetime.strptime(trip["end_date"], "%Y-%m-%d").date()
    days, d = [], start
    while d <= end:
        days.append(str(d))
        d += timedelta(days=1)
    return days

# ==================== DESTINATIONS DB ====================
BAC = "Miền Bắc"
TRUNG = "Miền Trung & Tây Nguyên"
NAM = "Miền Nam"


def _d(region, aka, attractions, food, entertainment, resorts):
    return {
        "region": region,
        "aka": aka,
        "attractions": attractions,
        "food": food,
        "entertainment": entertainment,
        "resorts": resorts,
    }


DESTINATIONS = {
    # ===================== MIỀN BẮC =====================
    "Hà Nội": _d(
        BAC, ["Thăng Long"],
        ["Hồ Hoàn Kiếm", "Văn Miếu Quốc Tử Giám", "Lăng Chủ tịch Hồ Chí Minh",
         "Phố cổ Hà Nội", "Hồ Tây", "Hoàng thành Thăng Long", "Chùa Hương",
         "Chùa Một Cột", "Đền Ngọc Sơn", "Chùa Trấn Quốc", "Nhà tù Hỏa Lò",
         "Nhà thờ Lớn Hà Nội", "Cầu Long Biên", "Bảo tàng Dân tộc học Việt Nam",
         "Bảo tàng Lịch sử Quân sự Việt Nam", "Làng cổ Đường Lâm",
         "Vườn quốc gia Ba Vì", "Chùa Thầy", "Chùa Tây Phương", "Thành Cổ Loa"],
        ["Phở Thìn", "Bún chả Hương Liên", "Bánh mì 25", "Chả cá Lã Vọng",
         "Bún bò Nam Bộ", "Cà phê trứng Giảng", "Bún đậu mắm tôm",
         "Bún thang", "Bún riêu cua", "Bánh cuốn Thanh Trì", "Bánh tôm Hồ Tây",
         "Phở cuốn Ngũ Xã", "Xôi xéo", "Cốm làng Vòng", "Kem Tràng Tiền",
         "Bún ốc Hà Nội"],
        ["Công viên Thủ Lệ", "Vincom Mega Mall Times City", "Nhà hát lớn Hà Nội",
         "Múa rối nước Thăng Long", "Phố đi bộ Hồ Gươm",
         "Làng gốm Bát Tràng", "Làng lụa Vạn Phúc", "Phố bích họa Phùng Hưng",
         "Phố đi bộ Trịnh Công Sơn", "Lotte Observation Deck", "Thiên Sơn Suối Ngà",
         "Chợ Đồng Xuân", "Phố Tạ Hiện"],
        ["InterContinental Hanoi Westlake", "Sofitel Legend Metropole",
         "Hanoi La Siesta", "Sheraton Hanoi Hotel",
         "Melia Hanoi", "JW Marriott Hanoi"],
    ),
    "Hải Phòng": _d(
        BAC, ["Hải Dương", "Cát Bà", "Đồ Sơn", "Lan Hạ"],
        ["Vườn quốc gia Cát Bà", "Vịnh Lan Hạ", "Bãi biển Đồ Sơn",
         "Nhà hát lớn Hải Phòng", "Khu di tích Côn Sơn - Kiếp Bạc",
         "Văn miếu Mao Điền",
         "Đảo Hòn Dấu", "Pháo đài Thần công Cát Bà", "Hang Quân Y",
         "Làng chài Việt Hải", "Đền Nghè", "Khu di tích Bạch Đằng Giang",
         "Đảo Cò Chi Lăng Nam", "Đền thờ Chu Văn An"],
        ["Bánh đa cua", "Bánh mì cay Hải Phòng", "Nem cua bể",
         "Bánh đậu xanh Hải Dương",
         "Bún cá cay Hải Phòng", "Bánh bèo Hải Phòng", "Giá bể xào", "Lẩu cua đồng",
         "Cà phê cốt dừa", "Bún tôm Hải Phòng", "Vải thiều Thanh Hà",
         "Bánh gai Ninh Giang", "Chả rươi Tứ Kỳ"],
        ["Chèo kayak Vịnh Lan Hạ", "Lễ hội chọi trâu Đồ Sơn", "Công viên Tam Bạc",
         "Bãi tắm Cát Cò", "Bãi biển Tùng Thu", "Phố đi bộ Tam Bạc", "Leo núi Ngự Lâm"],
        ["Cát Bà Island Resort & Spa", "Flamingo Cát Bà Beach Resort",
         "Hòn Dấu Resort"],
    ),
    "Tuyên Quang": _d(
        BAC, ["Hà Giang", "Đồng Văn", "Mã Pí Lèng", "Na Hang",
         "Hoàng Su Phì", "Mèo Vạc", "Quản Bạ"],
        ["Cao nguyên đá Đồng Văn", "Đèo Mã Pí Lèng", "Cột cờ Lũng Cú",
         "Dinh thự họ Vương", "Cổng trời Quản Bạ", "Khu di tích Tân Trào",
         "Hồ Na Hang - Lâm Bình",
         "Sông Nho Quế", "Hẻm Tu Sản", "Phố cổ Đồng Văn", "Núi Đôi Quản Bạ",
         "Dốc Thẩm Mã", "Làng văn hóa Lũng Cẩm", "Làng Lô Lô Chải",
         "Ruộng bậc thang Hoàng Su Phì", "Thác Khuổi Nhi", "Động Tiên (Hàm Yên)",
         "Đền Hạ Tuyên Quang", "Căng Bắc Mê"],
        ["Thắng cố", "Mèn mén", "Cháo ấu tẩu", "Thịt trâu gác bếp",
         "Bánh tam giác mạch",
         "Xôi ngũ sắc", "Thắng dền", "Bánh cuốn trứng Đồng Văn", "Phở Tráng Kìm",
         "Lẩu gà đen", "Cam sành Hàm Yên", "Bánh gai Chiêm Hóa", "Mật ong bạc hà",
         "Rượu ngô Thanh Vân"],
        ["Lễ hội hoa tam giác mạch", "Chợ phiên Đồng Văn", "Chợ tình Khâu Vai",
         "Chèo thuyền hồ Na Hang",
         "Đi thuyền sông Nho Quế", "Chợ phiên Mèo Vạc", "Lễ hội Thành Tuyên",
         "Suối khoáng Mỹ Lâm", "Trekking Tây Côn Lĩnh"],
        ["Panhou Village Resort", "Homestay Thôn Tha (Quản Bạ)",
         "Homestay Mèo Vạc"],
    ),
    "Lào Cai": _d(
        BAC, ["Yên Bái", "Sa Pa", "Sapa", "Mù Cang Chải", "Y Tý",
         "Bắc Hà", "Nghĩa Lộ", "Tú Lệ"],
        ["Fansipan", "Bản Cát Cát", "Thác Bạc", "Nhà thờ đá Sa Pa",
         "Bản Tả Van", "Ruộng bậc thang Mù Cang Chải", "Đèo Khau Phạ",
         "Hồ Thác Bà",
         "Bản Tả Phìn", "Bản Lao Chải", "Đèo Ô Quy Hồ", "Cổng trời Sa Pa",
         "Thung lũng Mường Hoa", "Bãi đá cổ Sa Pa", "Dinh thự Hoàng A Tưởng",
         "Đồi mâm xôi Mù Cang Chải", "Thung lũng Tú Lệ", "Cánh đồng Mường Lò",
         "Suối Giàng", "Đền Bảo Hà"],
        ["Thắng cố", "Lợn cắp nách", "Cá hồi Sa Pa", "Rượu táo mèo",
         "Xôi ngũ sắc", "Cốm Tú Lệ",
         "Phở chua Bắc Hà", "Đồ nướng Sa Pa", "Lẩu cá tầm", "Cơm lam",
         "Thịt trâu gác bếp", "Rượu ngô Bản Phố", "Mận tam hoa Bắc Hà",
         "Chè Shan tuyết Suối Giàng"],
        ["Cáp treo Fansipan", "Trekking bản làng", "Chợ tình Sa Pa",
         "Chợ đêm Sa Pa", "Quảng trường Sa Pa",
         "Chợ phiên Bắc Hà", "Khu du lịch Hàm Rồng", "Tắm lá thuốc người Dao Đỏ",
         "Dù lượn đèo Khau Phạ", "Săn mây Y Tý", "Tắm suối khoáng Tú Lệ",
         "Tàu hỏa leo núi Mường Hoa"],
        ["Hotel de la Coupole - MGallery", "Victoria Sapa Resort & Spa",
         "Topas Ecolodge", "Pao's Sapa Leisure Hotel",
         "Silk Path Grand Sapa Resort", "Mù Cang Chải Ecolodge"],
    ),
    "Thái Nguyên": _d(
        BAC, ["Bắc Kạn", "Ba Bể", "Hồ Núi Cốc"],
        ["Hồ Ba Bể", "Hồ Núi Cốc", "Bảo tàng Văn hóa các dân tộc Việt Nam",
         "Đồi chè Tân Cương", "Thác Đầu Đẳng", "An toàn khu ATK Định Hóa",
         "Động Puông", "Ao Tiên", "Động Hua Mạ", "Đảo An Mạ",
         "Hang Phượng Hoàng - Suối Mỏ Gà", "Đền Đuổm", "Chùa Hang Thái Nguyên",
         "Động Nàng Tiên (Na Rì)", "Vườn quốc gia Ba Bể"],
        ["Chè Thái Nguyên", "Bánh chưng Bờ Đậu", "Cá suối nướng Ba Bể",
         "Cơm lam",
         "Tôm chua Ba Bể", "Miến dong Na Rì", "Bánh ngải", "Bánh gio Bắc Kạn",
         "Đậu phụ Bình Long", "Nem chua Đại Từ", "Hồng không hạt Bắc Kạn"],
        ["Khu du lịch hồ Núi Cốc", "Chèo thuyền hồ Ba Bể", "Hái chè và thưởng trà",
         "Kayak hồ Ba Bể", "Lễ hội Lồng Tồng Ba Bể", "Festival Trà Thái Nguyên",
         "Hồ Ghềnh Chè", "Suối Kẹm La Bằng"],
        ["Homestay Pác Ngòi (Ba Bể)", "Khu nghỉ dưỡng ven hồ Núi Cốc"],
    ),
    "Phú Thọ": _d(
        BAC, ["Vĩnh Phúc", "Hòa Bình", "Tam Đảo", "Mai Châu", "Đền Hùng",
         "Việt Trì", "Kim Bôi"],
        ["Đền Hùng", "Tam Đảo", "Thiền viện Trúc Lâm Tây Thiên",
         "Vườn quốc gia Xuân Sơn", "Thung lũng Mai Châu", "Hồ Hòa Bình",
         "Thung Nai",
         "Đầm Ao Châu", "Đồi chè Long Cốc", "Nhà thờ đá Tam Đảo", "Tháp Bình Sơn",
         "Vườn quốc gia Tam Đảo", "Động Thác Bờ", "Đèo Thung Khe", "Thác Gò Lào",
         "Bảo tàng Không gian văn hóa Mường", "Miếu Lãi Lèn"],
        ["Thịt chua Thanh Sơn", "Gà đồi Tam Đảo", "Cá thính Lâm Thao",
         "Cơm lam Mai Châu", "Bê chao Mai Châu",
         "Bánh tai Phú Thọ", "Rau sắn muối chua", "Bưởi Đoan Hùng",
         "Ngọn su su Tam Đảo", "Cá nướng sông Đà", "Cam Cao Phong", "Lợn mán thui luồng"],
        ["Flamingo Đại Lải", "Khu nước khoáng nóng Thanh Thủy",
         "Lễ hội Đền Hùng", "Bản Lác Mai Châu",
         "Suối khoáng Kim Bôi", "Săn mây Hang Kia - Pà Cò", "Hát Xoan Phú Thọ",
         "Đạp xe Mai Châu", "Du thuyền hồ Hòa Bình"],
        ["Flamingo Đại Lải Resort", "Tam Đảo Belvedere Resort",
         "Mai Châu Lodge", "Mai Châu Ecolodge",
         "Serena Resort Kim Bôi", "Avana Retreat Mai Châu"],
    ),
    "Bắc Ninh": _d(
        BAC, ["Bắc Giang", "Tây Yên Tử", "Quan họ", "Lục Ngạn"],
        ["Chùa Dâu", "Chùa Bút Tháp", "Đền Đô", "Chùa Phật Tích",
         "Khu di tích Tây Yên Tử", "Chùa Vĩnh Nghiêm", "Hồ Cấm Sơn",
         "Văn miếu Bắc Ninh", "Đền Bà Chúa Kho", "Thành cổ Bắc Ninh", "Đình Đình Bảng",
         "Chùa Bổ Đà", "Làng cổ Thổ Hà", "Khu di tích Hoàng Hoa Thám",
         "Rừng nguyên sinh Khe Rỗ", "Hồ Khuôn Thần"],
        ["Bánh phu thê Đình Bảng", "Nem Bùi", "Bánh đa Kế", "Vải thiều Lục Ngạn",
         "Gà đồi Yên Thế",
         "Cháo thái Đình Tổ", "Bánh khoai Thị Cầu", "Bánh tẻ Làng Chờ",
         "Bánh khúc làng Diềm", "Mì gạo Chũ", "Bánh đúc Đồng Quan", "Rượu làng Vân"],
        ["Hát dân ca Quan họ", "Làng tranh Đông Hồ", "Làng gốm Phù Lãng",
         "Làng đúc đồng Đại Bái",
         "Hội Lim", "Làng quan họ Diềm", "Làng gỗ mỹ nghệ Đồng Kỵ",
         "Vườn vải thiều Lục Ngạn", "Cáp treo Tây Yên Tử", "Đồng Cao (Sơn Động)"],
        ["Khu du lịch sinh thái Suối Mỡ", "Homestay vườn vải Lục Ngạn"],
    ),
    "Quảng Ninh": _d(
        BAC, ["Hạ Long", "Vân Đồn", "Cô Tô", "Móng Cái", "Yên Tử",
         "Cẩm Phả", "Bình Liêu", "Quan Lạn"],
        ["Vịnh Hạ Long", "Động Thiên Cung", "Đảo Tuần Châu", "Hang Sửng Sốt",
         "Yên Tử", "Vịnh Bái Tử Long", "Đảo Cô Tô", "Đảo Quan Lạn",
         "Hang Đầu Gỗ", "Đảo Ti Tốp", "Hòn Trống Mái Hạ Long", "Bảo tàng Quảng Ninh",
         "Núi Bài Thơ", "Chùa Ba Vàng", "Đền Cửa Ông", "Chùa Cái Bầu",
         "Ruộng bậc thang Bình Liêu", "Mũi Sa Vĩ", "Đảo Quan Lạn - Minh Châu",
         "Bãi đá Cầu Mỵ (Cô Tô)", "Làng chài Cửa Vạn"],
        ["Chả mực Hạ Long", "Bún bề bề", "Sá sùng", "Ngán Vân Đồn",
         "Bánh cuốn chả mực",
         "Bánh gật gù Tiên Yên", "Gà đồi Tiên Yên", "Cù kỳ Hạ Long",
         "Sam biển Quảng Yên", "Bún xào ngán", "Ruốc lỗ", "Rượu mơ Yên Tử",
         "Nem chua Quảng Yên"],
        ["Sun World Hạ Long", "Cáp treo Nữ Hoàng", "Du thuyền ngủ đêm",
         "Kayak vịnh Hạ Long", "Phố đi bộ Bãi Cháy",
         "Bãi biển Trà Cổ", "Bãi tắm Bãi Cháy", "Đảo Cái Chiên",
         "Suối khoáng nóng Yoko Onsen Quang Hanh", "Chợ đêm Hạ Long",
         "Leo sống lưng khủng long Bình Liêu", "Lễ hội Yên Tử"],
        ["Vinpearl Resort & Spa Hạ Long", "Paradise Cruise",
         "Wyndham Legend Hạ Long", "Novotel Hạ Long Bay",
         "Legacy Yên Tử - MGallery"],
    ),
    "Ninh Bình": _d(
        BAC, ["Hà Nam", "Nam Định", "Tràng An", "Tam Cốc", "Cúc Phương",
         "Hoa Lư", "Bái Đính", "Tam Chúc"],
        ["Tràng An", "Tam Cốc - Bích Động", "Cố đô Hoa Lư", "Chùa Bái Đính",
         "Vườn quốc gia Cúc Phương", "Đầm Vân Long", "Hang Múa",
         "Nhà thờ đá Phát Diệm", "Phủ Dầy", "Vườn quốc gia Xuân Thủy",
         "Phố cổ Hoa Lư", "Thung Nham", "Tuyệt Tình Cốc (Động Am Tiên)",
         "Chùa Tam Chúc", "Đền Trần Nam Định", "Chùa Phổ Minh", "Nhà thờ đổ Hải Lý",
         "Chùa Địa Tạng Phi Lai", "Bảo tàng Nam Định", "Nhà thờ Phú Nhai",
         "Đền Trần Thương"],
        ["Dê núi Ninh Bình", "Cơm cháy Ninh Bình", "Gỏi nhệch", "Phở bò Nam Định",
         "Chuối ngự Đại Hoàng", "Bánh cuốn Phủ Lý",
         "Ốc núi Ninh Bình", "Miến lươn Ninh Bình", "Nem Yên Mạc", "Mắm tép Gia Viễn",
         "Bánh xíu páo Nam Định", "Kẹo sìu châu", "Nem nắm Giao Thủy",
         "Cá kho làng Vũ Đại", "Bánh nhãn Hải Hậu"],
        ["Chèo thuyền Tràng An", "Đạp xe Tam Cốc", "Leo Hang Múa",
         "Khu du lịch Tam Chúc", "Làng thêu Văn Lâm",
         "Đầm sen Hang Múa", "Xem linh trưởng Cúc Phương", "Suối khoáng Kênh Gà",
         "Biển Thịnh Long", "Biển Quất Lâm", "Chợ Viềng", "Làng nghề trống Đọi Tam"],
        ["Emeralda Resort Ninh Bình", "Tam Cốc Garden Resort",
         "Hidden Charm Ninh Bình",
         "Vedana Resort Ninh Bình"],
    ),
    "Hưng Yên": _d(
        BAC, ["Thái Bình", "Phố Hiến", "Đồng Châu", "Ecopark",
         "Cồn Vành", "Thái Thụy"],
        ["Phố Hiến", "Đền Đa Hòa - Chử Đồng Tử", "Văn miếu Xích Đằng",
         "Chùa Keo", "Đền Trần Thái Bình", "Biển Đồng Châu",
         "Làng Nôm", "Chùa Nôm", "Đền Mẫu Hưng Yên", "Chùa Chuông", "Đền Đồng Bằng",
         "Đền Tiên La", "Nhà thờ Bác Trạch", "Khu lưu niệm Nguyễn Văn Linh",
         "Biển Vô Cực (Thái Thụy)"],
        ["Nhãn lồng Hưng Yên", "Gà Đông Tảo", "Chả gà Mễ Sở",
         "Bánh cáy làng Nguyễn",
         "Bún thang lươn Phố Hiến", "Ếch om Phượng Tường", "Tương Bần",
         "Bánh răng bừa Văn Giang", "Canh cá Quỳnh Côi", "Bún bung Thái Bình",
         "Bánh nghệ Thái Bình", "Gỏi nhệch Thái Thụy"],
        ["Ecopark", "Lễ hội Chử Đồng Tử", "Khu du lịch sinh thái Đồng Châu",
         "Làng hương Cao Thôn", "Cồn Vành", "Cồn Đen", "Làng chèo Khuốc",
         "Rối nước làng Nguyễn", "Làng chạm bạc Đồng Xâm", "Lễ hội chùa Keo"],
        ["Khu nghỉ dưỡng biển Đồng Châu"],
    ),
    "Cao Bằng": _d(
        BAC, ["Bản Giốc", "Pác Bó", "Trùng Khánh"],
        ["Thác Bản Giốc", "Động Ngườm Ngao", "Hồ Thang Hen",
         "Khu di tích Pác Bó", "Núi Mắt Thần", "Phja Oắc - Phja Đén",
         "Đèo Mã Phục", "Đèo Khau Cốc Chà", "Hồ Bản Viết",
         "Chùa Phật tích Trúc Lâm Bản Giốc", "Rừng Trần Hưng Đạo", "Làng đá Khuổi Ky",
         "Động Dơi (Hạ Lang)", "Đồng cỏ Ba Quáng", "Hang Pác Bó"],
        ["Bánh cuốn Trùng Khánh", "Vịt quay 7 vị", "Hạt dẻ Trùng Khánh",
         "Phở chua Cao Bằng",
         "Bánh áp chao", "Bánh khảo", "Bánh trứng kiến", "Xôi trám",
         "Lạp xưởng Cao Bằng", "Miến dong Phia Đén", "Bánh coóng phù"],
        ["Suối Lê Nin", "Chèo bè sông Quây Sơn", "Chợ phiên Cao Bằng",
         "Làng rèn Phúc Sen", "Làng hương Phja Thắp", "Lễ hội thác Bản Giốc",
         "Phố đi bộ Kim Đồng", "Làng giấy bản Dìa Trên"],
        ["Homestay Pác Bó", "Homestay Bản Giốc"],
    ),
    "Lạng Sơn": _d(
        BAC, ["Mẫu Sơn", "Kỳ Lừa", "Hữu Nghị",
         "Đồng Đăng", "Bắc Sơn"],
        ["Chùa Tam Thanh", "Động Nhị Thanh", "Thành nhà Mạc", "Khu du lịch Mẫu Sơn",
         "Ải Chi Lăng", "Khu du lịch Bắc Sơn",
         "Núi Tô Thị", "Đền Kỳ Cùng", "Đền Tả Phủ", "Đền Mẫu Đồng Đăng",
         "Cửa khẩu Hữu Nghị", "Thung lũng Bắc Sơn", "Đỉnh Nà Lay", "Hang Gió",
         "Đồng cỏ Khau Slao (Đồng Lâm)", "Chùa Tiên - Giếng Tiên"],
        ["Phở chua Lạng Sơn", "Vịt quay Lạng Sơn", "Khâu nhục", "Lợn quay Lạng Sơn",
         "Mác mật",
         "Bánh cuốn trứng Lạng Sơn", "Bánh áp chao", "Bánh cao sằng", "Na Chi Lăng",
         "Coóng phù", "Gà sáu ngón Mẫu Sơn", "Hồng Bảo Lâm", "Rượu Mẫu Sơn"],
        ["Chợ đêm Kỳ Lừa", "Săn mây Mẫu Sơn", "Lễ hội Lồng Tồng",
         "Chợ Đông Kinh", "Lễ hội Kỳ Cùng - Tả Phủ", "Chợ Tân Thanh",
         "Cắm trại Đồng Lâm", "Làng du lịch Quỳnh Sơn"],
        ["Khu nghỉ dưỡng Mẫu Sơn"],
    ),
    "Điện Biên": _d(
        BAC, ["Điện Biên Phủ", "Mường Thanh"],
        ["Đồi A1", "Hầm Đờ Cát", "Bảo tàng Chiến thắng Điện Biên Phủ",
         "Cánh đồng Mường Thanh", "Hồ Pá Khoang", "Thành Bản Phủ",
         "Tượng đài Chiến thắng Điện Biên Phủ", "Sở chỉ huy Mường Phăng",
         "Cầu Mường Thanh", "Đồi Him Lam", "Nghĩa trang liệt sĩ A1", "Đèo Pha Đin",
         "A Pa Chải - Cực Tây", "Động Pa Thơm", "Tháp Mường Luân", "Động Xá Nhè"],
        ["Pa pỉnh tộp", "Xôi nếp nương", "Thịt trâu gác bếp",
         "Gạo Điện Biên",
         "Gà đen Tủa Chùa", "Vịt om hoa chuối", "Chẩm chéo", "Rau hoa ban",
         "Bánh khẩu xén", "Măng đắng", "Cơm lam"],
        ["Lễ hội hoa ban", "Hồ Pá Khoang chèo thuyền", "Chợ phiên Điện Biên",
         "Đảo hoa anh đào Pá Khoang", "Suối khoáng nóng U Va", "Suối khoáng Hua Pe",
         "Bản văn hóa Phiêng Lơi", "Bản Mển", "Chợ phiên Tả Sìn Thàng"],
        ["Mường Thanh Grand Điện Biên Phủ"],
    ),
    "Lai Châu": _d(
        BAC, ["Sìn Hồ", "Ô Quy Hồ", "Putaleng", "Rồng Mây",
         "Tam Đường", "Phong Thổ", "Sin Suối Hồ"],
        ["Đèo Ô Quy Hồ", "Cầu kính Rồng Mây", "Thác Tác Tình",
         "Đỉnh Putaleng", "Cao nguyên Sìn Hồ",
         "Bản Sin Suối Hồ", "Thác Trái Tim", "Động Pu Sam Cáp", "Đỉnh Pu Si Lung",
         "Đỉnh Bạch Mộc Lương Tử", "Đỉnh Tả Liên Sơn", "Bản Sì Thâu Chải",
         "Cánh đồng Mường Than", "Đồi chè Tân Uyên", "Dinh thự Đèo Văn Long",
         "Bản Vàng Pheo"],
        ["Thịt trâu gác bếp", "Gà đen Sìn Hồ", "Cá hồi Tam Đường",
         "Pa pỉnh tộp", "Xôi tím Lai Châu", "Lam nhọ", "Thịt lợn gác bếp",
         "Nộm rau dớn", "Canh tiết lá đắng", "Rêu đá nướng", "Miến dong Bình Lư"],
        ["Trekking Putaleng", "Săn mây Ô Quy Hồ", "Check-in Cầu kính Rồng Mây",
         "Chợ phiên Sìn Hồ", "Chợ phiên Dào San", "Chợ đêm San Thàng",
         "Dù lượn Putaleng", "Suối khoáng nóng Vàng Pó", "Săn mây Sin Suối Hồ"],
        ["Homestay Sìn Hồ"],
    ),
    "Sơn La": _d(
        BAC, ["Mộc Châu", "Bản Áng", "Mường La",
         "Tà Xùa", "Bắc Yên", "Quỳnh Nhai"],
        ["Cao nguyên Mộc Châu", "Đồi chè trái tim", "Thác Dải Yếm",
         "Rừng thông Bản Áng", "Nhà tù Sơn La", "Động Sơn Mộc Hương",
         "Tà Xùa", "Sống lưng khủng long Tà Xùa", "Ngũ động Bản Ôn", "Đỉnh Pha Luông",
         "Thung lũng mận Nà Ka", "Thác Nàng Tiên", "Thủy điện Sơn La",
         "Đồi chè Mộc Sương", "Ngọc Chiến", "Tháp Mường Và"],
        ["Sữa bò Mộc Châu", "Chẩm chéo", "Pa pỉnh tộp", "Thịt trâu gác bếp",
         "Mận hậu Mộc Châu",
         "Bê chao Mộc Châu", "Cá suối Mộc Châu", "Xôi sắn", "Nậm pịa", "Khoai sọ mán",
         "Táo mèo Bắc Yên", "Dâu tây Mộc Châu", "Cải mèo xào"],
        ["Mộc Châu Island", "Cầu kính Bạch Long", "Lễ hội hoa mận",
         "Happy Land Mộc Châu", "Săn mây Tà Xùa", "Suối nước nóng Ngọc Chiến",
         "Chợ tình Mộc Châu", "Du thuyền Quỳnh Nhai", "Lễ hội Tết Độc lập Mộc Châu"],
        ["Homestay Bản Áng", "Homestay Mộc Châu"],
    ),

    # ===================== MIỀN TRUNG & TÂY NGUYÊN =====================
    "Thanh Hóa": _d(
        TRUNG, ["Sầm Sơn", "Pù Luông", "Thành nhà Hồ",
         "Hải Tiến", "Bến En"],
        ["Thành nhà Hồ", "Biển Sầm Sơn", "Vườn quốc gia Bến En",
         "Suối cá thần Cẩm Lương", "Khu di tích Lam Kinh", "Pù Luông",
         "Cầu Hàm Rồng", "Đền Độc Cước", "Đền Bà Triệu", "Động Từ Thức", "Thác Mây",
         "Thác Hiêu", "Đền Sòng Sơn", "Hang Con Moong", "Đảo Nghi Sơn",
         "Khu bảo tồn Xuân Liên", "Động Bo Cúng"],
        ["Nem chua Thanh Hóa", "Bánh gai Tứ Trụ", "Bánh răng bừa",
         "Hải sản Sầm Sơn",
         "Bánh cuốn Thanh Hóa", "Chả tôm Thanh Hóa", "Bánh khoái tép",
         "Gỏi cá nhệch Nga Sơn", "Chè lam Phủ Quảng", "Phi cầu Sài", "Mắm tép Hà Yên",
         "Vịt Cổ Lũng", "Bưởi Luận Văn"],
        ["FLC Sầm Sơn", "Quảng trường biển Sầm Sơn", "Hòn Trống Mái",
         "Trekking Pù Luông",
         "Biển Hải Tiến", "Biển Hải Hòa", "Biển Bãi Đông", "Sun World Sầm Sơn",
         "Chợ phiên Phố Đoàn", "Bản Đôn (Pù Luông)"],
        ["FLC Grand Hotel Sầm Sơn", "Pù Luông Retreat",
         "Pù Luông Eco Garden"],
    ),
    "Nghệ An": _d(
        TRUNG, ["Vinh", "Cửa Lò", "Pù Mát",
         "Nam Đàn", "Con Cuông"],
        ["Khu di tích Kim Liên (Làng Sen)", "Biển Cửa Lò", "Vườn quốc gia Pù Mát",
         "Đảo Chè", "Thác Khe Kèm", "Đền Cuông",
         "Thành cổ Vinh", "Đền thờ Vua Quang Trung (Núi Dũng Quyết)", "Đảo Hòn Ngư",
         "Đồi chè Thanh Chương", "Đền Ông Hoàng Mười", "Truông Bồn", "Mường Lống",
         "Thẩm Ồm", "Thác Xao Va", "Đền Cờn", "Hang Bua",
         "Cánh đồng hoa hướng dương Nghĩa Đàn"],
        ["Cháo lươn Vinh", "Súp lươn Nghệ An", "Nhút Thanh Chương",
         "Bánh mướt Nghệ An",
         "Bánh mướt lòng lợn", "Mực nháy Cửa Lò", "Cà pháo Nghệ An", "Tương Nam Đàn",
         "Bê thui Nam Đàn", "Cam Vinh", "Bánh đa Đô Lương", "Bánh ngào"],
        ["Quảng trường Hồ Chí Minh (Vinh)", "Bãi biển Cửa Lò", "Biển Quỳnh",
         "Biển Diễn Thành", "Bãi Lữ", "Đi thuyền sông Giăng", "VinWonders Cửa Hội",
         "Săn mây Mường Lống", "Lễ hội Làng Sen"],
        ["Khu nghỉ dưỡng ven biển Cửa Lò",
         "Bãi Lữ Resort"],
    ),
    "Hà Tĩnh": _d(
        TRUNG, ["Thiên Cầm", "Đồng Lộc", "Vũ Quang"],
        ["Ngã ba Đồng Lộc", "Chùa Hương Tích", "Biển Thiên Cầm",
         "Khu lưu niệm Nguyễn Du", "Hồ Kẻ Gỗ", "Vườn quốc gia Vũ Quang",
         "Đèo Ngang", "Đền Chợ Củi", "Đền Bà Hải (Chế Thắng phu nhân)",
         "Khu lưu niệm Hà Huy Tập", "Khu lưu niệm Trần Phú", "Mộ Hải Thượng Lãn Ông",
         "Thác Vũ Môn", "Làng cổ Trường Lưu", "Hải đăng Kỳ Lợi", "Đồi chè Tây Sơn"],
        ["Kẹo cu đơ", "Mực nhảy Vũng Áng", "Cam bù Hương Sơn",
         "Bún bò Đò Trai", "Ram bánh mướt", "Bánh bèo Hà Tĩnh", "Gỏi cá đục",
         "Bưởi Phúc Trạch", "Hến sông La", "Bánh gai Đức Yên", "Nhung hươu Hương Sơn"],
        ["Chèo thuyền hồ Kẻ Gỗ", "Biển Xuân Thành", "Biển Thiên Cầm",
         "Biển Thạch Hải", "Biển Lộc Hà", "Biển Kỳ Xuân", "Suối nước nóng Sơn Kim",
         "Nghe ví giặm sông La"],
        ["Khu nghỉ dưỡng biển Thiên Cầm"],
    ),
    "Quảng Trị": _d(
        TRUNG, ["Quảng Bình", "Phong Nha", "Đồng Hới", "Kẻ Bàng", "Sơn Đoòng",
         "Đông Hà", "Khe Sanh", "Tân Hóa"],
        ["Động Phong Nha", "Động Thiên Đường", "Hang Sơn Đoòng",
         "Thành cổ Quảng Trị", "Địa đạo Vịnh Mốc",
         "Cầu Hiền Lương - sông Bến Hải", "Biển Nhật Lệ",
         "Hang Én", "Hang Va", "Động Tiên Sơn", "Vũng Chùa - Đảo Yến",
         "Mộ Đại tướng Võ Nguyên Giáp", "Quảng Bình Quan", "Tượng đài Mẹ Suốt",
         "Nghĩa trang liệt sĩ Trường Sơn", "Nghĩa trang Đường 9", "Nhà tù Lao Bảo",
         "Sân bay Tà Cơn", "Thánh địa La Vang", "Đảo Cồn Cỏ", "Đồi cát Quang Phú",
         "Suối Bang", "Hệ thống hang động Tú Làn"],
        ["Cháo canh Quảng Bình", "Bánh ướt Đông Hà", "Bánh xèo Quảng Bình",
         "Cháo bột cá lóc Hải Lăng", "Bánh lọc bột sắn", "Bún hến Mai Xá",
         "Khoai deo Quảng Bình", "Lẩu cá khoai", "Gà nướng Phong Nha",
         "Bánh khoái Đồng Hới", "Nem chợ Sãi", "Cà phê Khe Sanh"],
        ["Hang Tối - Sông Chày", "Suối nước Moọc", "Biển Đá Nhảy",
         "Biển Cửa Việt",
         "Biển Cửa Tùng", "Biển Mỹ Thủy", "Trượt cát Quang Phú", "Zipline Sông Chày",
         "Trekking Tú Làn", "Ozo Treetop Park", "Săn mây Hướng Phùng", "Thác Tà Puồng"],
        ["Phong Nha Farmstay", "Chày Lập Farmstay", "Sun Spa Resort Đồng Hới"],
    ),
    "Huế": _d(
        TRUNG, ["Thừa Thiên Huế", "Lăng Cô", "Sông Hương",
         "Phú Bài", "Bạch Mã", "Tam Giang"],
        ["Đại Nội Huế", "Chùa Thiên Mụ", "Lăng Khải Định", "Lăng Tự Đức",
         "Cầu Trường Tiền", "Sông Hương", "Đầm Lập An",
         "Lăng Minh Mạng", "Lăng Gia Long", "Điện Hòn Chén", "Chùa Từ Hiếu",
         "Chùa Từ Đàm", "Đồi Vọng Cảnh", "Bảo tàng Cổ vật Cung đình Huế",
         "Đàn Nam Giao", "Trường Quốc học Huế", "Vườn quốc gia Bạch Mã",
         "Phá Tam Giang", "Làng cổ Phước Tích", "Nhà vườn An Hiên",
         "Cầu ngói Thanh Toàn", "Đèo Hải Vân", "Huyền Không Sơn Thượng", "Hồ Truồi"],
        ["Bún bò Huế", "Bánh bèo - nậm - lọc", "Cơm hến", "Chè Huế",
         "Bánh khoái",
         "Bún thịt nướng Huế", "Nem lụi", "Bánh canh cua Huế", "Bánh ép Huế",
         "Cơm âm phủ", "Bánh ram ít", "Vả trộn", "Mè xửng", "Tôm chua Huế",
         "Chè bột lọc heo quay", "Cà phê muối"],
        ["Nghe ca Huế trên sông Hương", "Chợ Đông Ba", "Biển Thuận An",
         "Suối khoáng nóng Thanh Tân",
         "Phố đi bộ Nguyễn Đình Chiểu", "Phố Tây Huế", "Festival Huế",
         "Làng hương Thủy Xuân", "Làng hoa giấy Thanh Tiên", "Biển Lăng Cô", "Suối Voi",
         "Rừng ngập mặn Rú Chá", "Hoàng hôn đầm Chuồn"],
        ["Azerai La Residence", "Banyan Tree Lăng Cô", "Angsana Lăng Cô",
         "Vedana Lagoon Resort & Spa",
         "Pilgrimage Village", "Laguna Lăng Cô"],
    ),
    "Đà Nẵng": _d(
        TRUNG, ["Quảng Nam", "Hội An", "Mỹ Sơn", "Cù Lao Chàm", "Sơn Trà",
         "Tam Kỳ", "Bà Nà"],
        ["Cầu Rồng", "Bà Nà Hills", "Bãi biển Mỹ Khê", "Ngũ Hành Sơn",
         "Phố cổ Hội An", "Thánh địa Mỹ Sơn", "Bán đảo Sơn Trà", "Cù Lao Chàm",
         "Chùa Linh Ứng Sơn Trà", "Bảo tàng Điêu khắc Chăm", "Đèo Hải Vân",
         "Hải Vân Quan", "Nhà thờ Con Gà", "Đỉnh Bàn Cờ", "Chùa Cầu",
         "Hội quán Phúc Kiến", "Nhà cổ Tấn Ký", "Rừng dừa Bảy Mẫu", "Tượng đài Mẹ Thứ",
         "Địa đạo Kỳ Anh", "Hồ Phú Ninh", "Bãi Rạng", "Rạn Nam Ô",
         "Làng bích họa Tam Thanh", "Tháp Chăm Khương Mỹ"],
        ["Mì Quảng", "Bánh xèo", "Bánh tráng cuốn thịt heo", "Cao lầu Hội An",
         "Cơm gà Hội An", "Bánh mì Phượng",
         "Bún chả cá Đà Nẵng", "Bún mắm nêm", "Bánh bao bánh vạc", "Hoành thánh Hội An",
         "Hến xào xúc bánh tráng", "Bê thui Cầu Mống", "Cơm gà Tam Kỳ", "Bánh đập",
         "Gỏi cá Nam Ô", "Kem bơ", "Chè bắp Hội An"],
        ["Asia Park", "Công viên nước Núi Thần Tài", "Cầu Vàng",
         "Cầu Tình Yêu", "Chợ đêm Hội An", "Thả đèn hoa đăng sông Hoài",
         "Chợ Hàn", "Chợ Cồn", "Chợ đêm Sơn Trà", "Cầu sông Hàn", "Bãi biển Non Nước",
         "Bãi biển An Bàng", "Biển Cửa Đại", "Làng rau Trà Quế", "Làng gốm Thanh Hà",
         "Làng mộc Kim Bồng", "Show Ký ức Hội An", "VinWonders Nam Hội An",
         "Khu du lịch Hòa Phú Thành", "Đi thuyền thúng Cẩm Thanh",
         "Suối khoáng Phước Nhơn"],
        ["Furama Resort Đà Nẵng", "InterContinental Danang Sun Peninsula",
         "TIA Wellness Resort", "Hyatt Regency Danang Resort",
         "Four Seasons Resort The Nam Hải", "Anantara Hội An",
         "Naman Retreat", "Pullman Danang Beach Resort", "Victoria Hội An Beach Resort",
         "Hoiana Resort"],
    ),
    "Quảng Ngãi": _d(
        TRUNG, ["Kon Tum", "Lý Sơn", "Măng Đen", "Sơn Mỹ",
         "Sa Huỳnh", "Ngọc Hồi"],
        ["Đảo Lý Sơn", "Thiên Ấn niêm hà", "Khu chứng tích Sơn Mỹ",
         "Cổng Tò Vò", "Nhà rông Kon Tum", "Cầu treo Kon Klor",
         "Khu du lịch Măng Đen",
         "Đỉnh Thới Lới", "Hang Câu", "Chùa Hang Lý Sơn", "Đảo Bé (An Bình)",
         "Gành Yến", "Mũi Ba Làng An", "Bệnh xá Đặng Thùy Trâm", "Thành cổ Châu Sa",
         "Nhà thờ gỗ Kon Tum", "Tòa Giám mục Kon Tum", "Ngục Kon Tum",
         "Cột mốc ba biên Bờ Y", "Chùa Khánh Lâm", "Làng Kon K'Tu", "Núi Ngọc Linh"],
        ["Don Quảng Ngãi", "Cá bống sông Trà", "Tỏi Lý Sơn", "Gà nướng cơm lam",
         "Ram bắp Quảng Ngãi", "Kẹo gương", "Kẹo mạch nha", "Gỏi tỏi Lý Sơn",
         "Cua huỳnh đế", "Gỏi lá Kon Tum", "Cá niên nướng", "Quế Trà Bồng"],
        ["Rừng thông Măng Đen", "Hồ Đăk Ke", "Lặn ngắm san hô Lý Sơn",
         "Bãi biển Mỹ Khê (Quảng Ngãi)", "Biển Sa Huỳnh", "Thác Pa Sỹ",
         "Thác Trắng Minh Long", "Suối Chí", "Lễ hội Khao lề thế lính Hoàng Sa"],
        ["Homestay Lý Sơn", "Khu nghỉ dưỡng Măng Đen"],
    ),
    "Gia Lai": _d(
        TRUNG, ["Bình Định", "Quy Nhơn", "Pleiku", "Biển Hồ",
         "Nhơn Lý", "Tây Sơn"],
        ["Eo Gió", "Kỳ Co", "Tháp Đôi", "Ghềnh Ráng Tiên Sa", "Biển Hồ (Pleiku)",
         "Thác Phú Cường", "Núi lửa Chư Đăng Ya", "Tháp Bánh Ít",
         "Tháp Dương Long", "Tháp Cánh Tiên", "Thành Hoàng Đế", "Bảo tàng Quang Trung",
         "Trung tâm ICISE", "Nhà thờ Chính tòa Quy Nhơn", "Mộ Hàn Mặc Tử",
         "Cù Lao Xanh", "Hầm Hô", "Chùa Thiên Hưng", "Nhà lao Pleiku",
         "Chùa Minh Thành", "Vườn quốc gia Kon Ka Kinh", "Thác K50 (Hang Én)",
         "Hàng thông trăm tuổi", "Biển hồ Chè"],
        ["Bún chả cá Quy Nhơn", "Bánh xèo tôm nhảy", "Nem chợ Huyện",
         "Bánh ít lá gai", "Phở khô Gia Lai",
         "Bánh hỏi cháo lòng", "Bún rạm Phù Mỹ", "Bún tôm Châu Trúc", "Tré Bình Định",
         "Rượu Bàu Đá", "Bánh hồng Tam Quan", "Bún mắm cua Pleiku",
         "Bò một nắng muối kiến vàng", "Gà nướng sa lửa", "Cà phê Pleiku"],
        ["Bãi Xép", "Hòn Khô", "Quảng trường Đại Đoàn Kết (Pleiku)",
         "Lặn ngắm san hô Kỳ Co",
         "Bãi biển Quy Nhơn", "Đồi cát Phương Mai", "Biển Trung Lương",
         "Làng chài Nhơn Lý", "FLC Zoo Safari", "Xem võ cổ truyền Bình Định",
         "Chợ đêm Quy Nhơn", "Lễ hội Cồng chiêng Gia Lai"],
        ["Anantara Quy Nhơn Villas", "AVANI Quy Nhơn Resort", "Casa Marina Resort",
         "FLC Luxury Resort Quy Nhơn"],
    ),
    "Khánh Hòa": _d(
        TRUNG, ["Nha Trang", "Ninh Thuận", "Phan Rang", "Cam Ranh", "Vĩnh Hy",
         "Ninh Chữ", "Bình Ba", "Diên Khánh"],
        ["Tháp Bà Ponagar", "Hòn Mun", "Bãi biển Nha Trang", "Vịnh Vĩnh Hy",
         "Vườn quốc gia Núi Chúa", "Tháp Po Klong Garai", "Đồi cát Nam Cương",
         "Hang Rái",
         "Chùa Long Sơn", "Nhà thờ Núi Nha Trang", "Viện Hải dương học", "Hòn Chồng",
         "Hòn Tằm", "Đảo Bình Ba", "Đảo Bình Hưng", "Đảo Điệp Sơn",
         "Mũi Đôi - Cực Đông", "Vịnh Vân Phong", "Tháp Hòa Lai", "Tháp Po Rome",
         "Đồng cừu An Hòa", "Bảo tàng Yersin", "Vườn quốc gia Phước Bình",
         "Thành cổ Diên Khánh"],
        ["Nem nướng Ninh Hòa", "Bún chả cá", "Bánh căn", "Bún sứa",
         "Nho Ninh Thuận", "Cừu nướng Ninh Thuận",
         "Bánh xèo mực Nha Trang", "Bún cá Nha Trang", "Bánh ướt Diên Khánh",
         "Tôm hùm Bình Ba", "Yến sào Khánh Hòa", "Bò nướng Lạc Cảnh",
         "Bánh canh chả cá Phan Rang", "Cơm gà Phan Rang", "Gỏi cá mai",
         "Dông cát nướng", "Táo Ninh Thuận"],
        ["Vinpearl Land Nha Trang", "Tắm bùn khoáng Tháp Bà", "I-Resort",
         "Lặn biển Hòn Mun", "Dù lượn trên biển",
         "Bãi Dài Cam Ranh", "Biển Dốc Lết", "Biển Ninh Chữ", "Biển Cà Ná",
         "Biển Bình Tiên", "Bãi Nhũ Tiên", "Hòn Lao (Đảo Khỉ)", "Suối Ba Hồ",
         "Thác Yang Bay", "Suối Hoa Lan", "Chợ Đầm", "Làng gốm Bàu Trúc",
         "Làng dệt Mỹ Nghiệp", "Vườn nho Ba Mọi", "Lướt ván diều Mỹ Hòa",
         "Cánh đồng muối Hòn Khói"],
        ["Vinpearl Resort Nha Trang", "Amiana Resort", "Six Senses Ninh Vân Bay",
         "Alma Resort Cam Ranh",
         "Mia Resort Nha Trang", "Amanoi Vĩnh Hy", "Fusion Resort Cam Ranh"],
    ),
    "Lâm Đồng": _d(
        TRUNG, ["Đà Lạt", "Bình Thuận", "Phan Thiết", "Mũi Né", "Đắk Nông",
                "Gia Nghĩa",
         "Bảo Lộc", "Lạc Dương", "Phú Quý", "Tà Đùng"],
        ["Hồ Xuân Hương", "Thung lũng Tình Yêu", "Dinh Bảo Đại", "Chợ Đà Lạt",
         "Đồi chè Cầu Đất", "Thác Datanla", "Đồi cát Mũi Né", "Suối Tiên Mũi Né",
         "Tháp Chàm Pôshanu", "Công viên địa chất Đắk Nông", "Thác Dray Sap",
         "Hải đăng Kê Gà",
         "Ga Đà Lạt", "Nhà thờ Con Gà Đà Lạt", "Nhà thờ Domaine de Marie",
         "Chùa Linh Phước", "Thiền viện Trúc Lâm Đà Lạt", "Đỉnh Langbiang",
         "Hồ Tuyền Lâm", "Hồ Than Thở", "Biệt thự Hằng Nga (Crazy House)", "Thác Prenn",
         "Thác Pongour", "Thác Voi", "Chùa Linh Ẩn", "Vườn quốc gia Bidoup - Núi Bà",
         "Bàu Trắng", "Đảo Phú Quý", "Núi Tà Cú", "Trường Dục Thanh",
         "Hòn Bà - Dinh Thầy Thím", "Cổ Thạch (Bãi đá bảy màu)", "Hồ Tà Đùng",
         "Vườn quốc gia Tà Đùng", "Hang động núi lửa Krông Nô"],
        ["Bánh căn", "Bánh mì xíu mại", "Lẩu gà lá é", "Bánh ướt lòng gà",
         "Nem nướng Bà Hùng", "Lẩu thả Phan Thiết",
         "Bánh tráng nướng Đà Lạt", "Sữa đậu nành Đà Lạt", "Kem bơ Đà Lạt",
         "Lẩu bò Ba Toa", "Atisô Đà Lạt", "Dâu tây Đà Lạt", "Cà phê chồn",
         "Mì Quảng Phan Thiết", "Bánh rế Phan Thiết", "Bánh quai vạc Phan Thiết",
         "Dông nướng Mũi Né", "Thanh long Bình Thuận", "Cá lăng sông Sêrêpôk"],
        ["Làng Cù Lần", "Máng trượt Datanla", "Quảng trường Lâm Viên",
         "Trượt cát Mũi Né", "Lướt ván diều Mũi Né",
         "Vườn hoa thành phố Đà Lạt", "Chợ đêm Đà Lạt", "Cáp treo Đà Lạt",
         "Đường hầm Đất Sét", "Săn mây Cầu Đất", "Làng hoa Vạn Thành",
         "Fresh Garden Đà Lạt", "Đồi Mộng Mơ", "Làng chài Mũi Né", "Bãi biển Đồi Dương",
         "NovaWorld Phan Thiết", "Trekking Tà Năng - Phan Dũng",
         "Lễ hội Nghinh Ông Phan Thiết"],
        ["Ana Mandara Villas Dalat", "Dalat Palace Heritage Hotel",
         "Terracotta Hotel & Resort", "Pandanus Resort Mũi Né",
         "Sea Links Beach Hotel",
         "Azerai Kê Gà Bay", "Edensee Lake Resort"],
    ),
    "Đắk Lắk": _d(
        TRUNG, ["Phú Yên", "Buôn Ma Thuột", "Tuy Hòa", "Hồ Lắk", "Buôn Đôn",
         "Sông Cầu", "Gành Đá Đĩa", "Yok Đôn"],
        ["Buôn Đôn", "Thác Dray Nur", "Hồ Lắk", "Bảo tàng Thế giới Cà phê",
         "Gành Đá Đĩa", "Mũi Điện (Đại Lãnh)", "Bãi Xép Phú Yên", "Vịnh Xuân Đài",
         "Vườn quốc gia Yok Đôn", "Vườn quốc gia Chư Yang Sin", "Thác Krông Kmar",
         "Buôn Ako Dhong", "Nhà đày Buôn Ma Thuột", "Bảo tàng Đắk Lắk",
         "Chùa Sắc tứ Khải Đoan", "Tháp Yang Prong", "Hồ Ea Kao", "Đồi Cư H'lăm",
         "Tháp Nhạn", "Nhà thờ Mằng Lăng", "Hòn Yến", "Đập Đồng Cam", "Đầm Cù Mông",
         "Hải đăng Gành Đèn", "Núi Đá Bia", "Vũng Rô"],
        ["Cà phê Buôn Ma Thuột", "Cơm lam gà nướng", "Mắt cá ngừ đại dương",
         "Bánh hỏi lòng heo", "Sò huyết Ô Loan",
         "Bún đỏ Buôn Ma Thuột", "Bún chìa", "Bò nhúng me", "Cà đắng",
         "Bánh ướt chồng đĩa", "Lẩu rau rừng", "Bún cá ngừ Tuy Hòa",
         "Bò một nắng Phú Yên", "Cơm gà Tuy Hòa", "Bánh căn Phú Yên",
         "Tôm hùm Sông Cầu", "Ghẹ Sông Cầu"],
        ["Lễ hội Cà phê Buôn Ma Thuột", "Đầm Ô Loan", "Bãi Môn",
         "Đi thuyền độc mộc Hồ Lắk", "Làng cà phê Trung Nguyên", "Bãi biển Tuy Hòa",
         "Biển Long Thủy", "Hòn Nưa", "Cao nguyên Vân Hòa", "Suối khoáng Triêm Đức",
         "Quảng trường Nghinh Phong", "Đón bình minh Mũi Điện"],
        ["Lak Resort", "Lak Tented Camp"],
    ),

    # ===================== MIỀN NAM =====================
    "Hồ Chí Minh": _d(
        NAM, ["Sài Gòn", "Bình Dương", "Bà Rịa - Vũng Tàu", "Vũng Tàu",
              "Côn Đảo", "Hồ Tràm",
         "Cần Giờ", "Củ Chi", "Thủ Dầu Một", "Long Hải"],
        ["Dinh Độc Lập", "Chợ Bến Thành", "Nhà thờ Đức Bà",
         "Bitexco Financial Tower", "Bảo tàng Chứng tích Chiến tranh",
         "Bưu điện Trung tâm Sài Gòn", "Địa đạo Củ Chi",
         "Tượng Chúa Kitô Vũng Tàu", "Nhà tù Côn Đảo", "Bạch Dinh",
         "Bến Nhà Rồng", "Nhà hát Thành phố", "Bảo tàng Lịch sử Việt Nam",
         "Bảo tàng Mỹ thuật TP.HCM", "Chùa Ngọc Hoàng", "Chùa Vĩnh Nghiêm",
         "Chùa Bà Thiên Hậu", "Nhà thờ Tân Định", "Hồ Con Rùa",
         "Chung cư 42 Nguyễn Huệ", "Chợ Lớn", "Rừng ngập mặn Cần Giờ", "Chùa Bửu Long",
         "Chùa Bà Thiên Hậu Bình Dương", "Nhà tù Phú Lợi", "Hải đăng Vũng Tàu",
         "Thích Ca Phật Đài", "Niết Bàn Tịnh Xá", "Nghĩa trang Hàng Dương",
         "Vườn quốc gia Côn Đảo", "Khu bảo tồn Bình Châu - Phước Bửu", "Núi Thị Vải",
         "Địa đạo Long Phước"],
        ["Bánh mì Huỳnh Hoa", "Phở Lệ", "Cơm tấm Sài Gòn", "Bánh xèo 46A",
         "Hủ tiếu Nam Vang", "Bánh khọt Vũng Tàu", "Lẩu cá đuối Vũng Tàu",
         "Bún riêu Sài Gòn", "Bột chiên", "Phá lấu", "Gỏi cuốn", "Súp cua",
         "Ốc Sài Gòn", "Bò kho", "Cà phê vợt", "Sủi cảo Hà Tôn Quyền", "Cơm gà xối mỡ",
         "Bánh tráng trộn", "Bánh bèo bì Bình Dương", "Gỏi gà măng cụt Lái Thiêu",
         "Bánh bông lan trứng muối Vũng Tàu", "Bánh canh Long Hương",
         "Mứt hạt bàng Côn Đảo", "Hải sản Cần Giờ"],
        ["Landmark 81", "Suối Tiên", "Phố đi bộ Nguyễn Huệ", "Đầm Sen",
         "Thảo Cầm Viên Sài Gòn", "Đại Nam Văn Hiến",
         "Phố Tây Bùi Viện", "Bến Bạch Đằng", "Buýt sông Sài Gòn",
         "Tuyến metro Bến Thành - Suối Tiên", "Đường sách Nguyễn Văn Bình",
         "Múa rối nước Rồng Vàng", "Phố ẩm thực Hồ Thị Kỷ", "Phố đi bộ Hồ Bán Nguyệt",
         "Vườn trái cây Lái Thiêu", "Làng gốm Bình Dương", "Làng tre Phú An",
         "Bãi Sau Vũng Tàu", "Bãi Trước Vũng Tàu", "Khu du lịch Hồ Mây",
         "Biển Long Hải", "Biển Hồ Cốc", "Suối khoáng nóng Bình Châu", "Bãi Đầm Trầu",
         "Đảo Khỉ Cần Giờ", "Lặn biển Côn Đảo"],
        ["Rex Hotel", "Caravelle Saigon", "Park Hyatt Saigon",
         "The Grand Hồ Tràm", "Six Senses Côn Đảo",
         "Hotel Majestic Saigon", "The Reverie Saigon", "Pullman Vũng Tàu",
         "Meliá Hồ Tràm"],
    ),
    "Cần Thơ": _d(
        NAM, ["Sóc Trăng", "Hậu Giang", "Ninh Kiều", "Cái Răng",
         "Vĩnh Châu", "Vị Thanh", "Ngã Bảy"],
        ["Bến Ninh Kiều", "Chợ nổi Cái Răng", "Nhà cổ Bình Thủy", "Chùa Ông",
         "Thiền viện Trúc Lâm Phương Nam", "Chùa Dơi (Sóc Trăng)",
         "Chợ nổi Ngã Bảy", "Khu bảo tồn Lung Ngọc Hoàng",
         "Chùa Pôthi Somrôn", "Đình Bình Thủy", "Khám lớn Cần Thơ", "Bảo tàng Cần Thơ",
         "Cầu Cần Thơ", "Cồn Sơn", "Chùa Đất Sét", "Chùa Chén Kiểu", "Chùa Kh'leang",
         "Chùa Som Rong", "Cù lao Dung", "Đền thờ Bác Hồ Long Mỹ",
         "Căn cứ Tỉnh ủy Cần Thơ"],
        ["Lẩu mắm", "Bánh cống Sóc Trăng", "Bún nước lèo Sóc Trăng",
         "Bánh pía Sóc Trăng", "Nem nướng Cái Răng",
         "Bánh xèo Cần Thơ", "Bánh tét lá cẩm", "Vịt nấu chao",
         "Bánh hỏi heo quay Phong Điền", "Ốc nướng tiêu xanh",
         "Chả cá thát lát Hậu Giang", "Bún gỏi dà", "Hủ tiếu cà ri",
         "Bò nướng ngói Mỹ Xuyên", "Rượu mận Sáu Tia", "Dâu Hạ Châu"],
        ["Vườn cò Bằng Lăng", "Du thuyền sông Hậu", "Làng du lịch Mỹ Khánh",
         "Chợ đêm Ninh Kiều",
         "Cầu đi bộ Ninh Kiều", "Chợ cổ Cần Thơ", "Lò hủ tiếu Sáu Hoài",
         "Vườn trái cây Phong Điền", "Ông Đề Mekong Ecolodge",
         "Lễ hội Oóc Om Bóc - Đua ghe ngo", "Biển Mỏ Ó", "Hồ Nước Ngọt",
         "Công viên Kittyd & Minnied", "Kênh xáng Xà No"],
        ["Victoria Cần Thơ Resort", "Azerai Cần Thơ",
         "Mường Thanh Luxury Cần Thơ",
         "Cồn Khương Resort"],
    ),
    "Đồng Nai": _d(
        NAM, ["Bình Phước", "Biên Hòa", "Cát Tiên", "Trị An", "Bà Rá",
         "Long Khánh", "Nhơn Trạch", "Đồng Xoài", "Bù Gia Mập"],
        ["Vườn quốc gia Cát Tiên", "Khu du lịch Bửu Long", "Văn miếu Trấn Biên",
         "Núi Bà Rá", "Hồ Trị An", "Chiến khu Đ",
         "Núi Chứa Chan", "Đảo Ó - Đồng Trường", "Chùa Ông Biên Hòa",
         "Nhà thờ Tân Triều", "Mộ cổ Hàng Gòn", "Đá Ba Chồng",
         "Đền thờ Nguyễn Hữu Cảnh", "Thác Mai - Bàu Nước Sôi",
         "Vườn quốc gia Bù Gia Mập", "Sóc Bom Bo", "Trảng cỏ Bù Lạch",
         "Căn cứ Tà Thiết", "Nhà giao tế Lộc Ninh", "Hồ Suối Lam"],
        ["Bưởi Tân Triều", "Cá lăng Trị An", "Hạt điều Bình Phước",
         "Gỏi cá Biên Hòa", "Lẩu lá khổ qua rừng", "Gà nướng cơm lam Bom Bo",
         "Chôm chôm Long Khánh", "Sầu riêng Long Khánh", "Canh thụt",
         "Rượu cần S'tiêng", "Dế chiên giòn", "Heo thả rông nướng"],
        ["Thác Giang Điền", "Chèo thuyền hồ Trị An", "Làng bưởi Tân Triều",
         "Khu du lịch Vườn Xoài", "Suối Mơ", "Thác Đá Hàn", "Khu du lịch Bò Cạp Vàng",
         "Làng gốm Biên Hòa", "Cắm trại hồ Trị An", "Vườn trái cây Long Khánh",
         "Xem thú đêm Nam Cát Tiên", "Thác Đứng (Bù Đăng)", "Cáp treo núi Chứa Chan"],
        ["Khu sinh thái Cát Tiên"],
    ),
    "Tây Ninh": _d(
        NAM, ["Long An", "Núi Bà Đen", "Đồng Tháp Mười", "Dầu Tiếng",
         "Tân An", "Trảng Bàng", "Mộc Bài"],
        ["Núi Bà Đen", "Tòa thánh Cao Đài", "Hồ Dầu Tiếng",
         "Vườn quốc gia Lò Gò - Xa Mát", "Khu đất ngập nước Láng Sen",
         "Căn cứ Trung ương Cục miền Nam", "Địa đạo An Thới", "Chùa Gò Kén",
         "Tháp Chót Mạt", "Tháp Bình Thạnh", "Tượng Phật Bà Tây Bổ Đà Sơn",
         "Cửa khẩu Mộc Bài", "Làng nổi Tân Lập", "Nhà Trăm Cột",
         "Làng cổ Phước Lộc Thọ", "Chùa Tôn Thạnh", "Di tích Bình Tả",
         "Lăng Nguyễn Huỳnh Đức", "Vàm Nhựt Tảo"],
        ["Bánh tráng phơi sương", "Bánh canh Trảng Bàng", "Muối tôm Tây Ninh",
         "Bò tơ Tây Ninh",
         "Bánh canh ghẹ Tây Ninh", "Ốc xu núi Bà Đen", "Mãng cầu Bà Đen", "Bò lá trốp",
         "Nem bưởi Tây Ninh", "Canh chua cá chốt", "Lạp xưởng Cần Đước",
         "Thanh long Châu Thành", "Rượu đế Gò Đen", "Dưa hấu Long Trì"],
        ["Cáp treo Núi Bà Đen", "Sun World Núi Bà Đen", "Khu du lịch Ma Thiên Lãnh",
         "Chợ Long Hoa", "Hội Yến Diêu Trì Cung", "Hội xuân Núi Bà",
         "Làng nghề bánh tráng Trảng Bàng", "Chèo xuồng rừng tràm Tân Lập",
         "Khu du lịch Cánh đồng bất tận", "Săn mây Núi Bà Đen"],
        ["Khu nghỉ dưỡng hồ Dầu Tiếng"],
    ),
    "Vĩnh Long": _d(
        NAM, ["Bến Tre", "Trà Vinh", "Cồn Phụng", "An Bình",
         "Chợ Lách", "Mang Thít", "Cầu Kè"],
        ["Cù lao An Bình", "Ao Bà Om", "Chùa Âng", "Cồn Phụng", "Biển Ba Động",
         "Văn Thánh Miếu Vĩnh Long", "Lò gạch Mang Thít", "Chùa Phật Ngọc Xá Lợi",
         "Nhà cổ Cai Cường", "Khu lưu niệm Võ Văn Kiệt", "Khu lưu niệm Phạm Hùng",
         "Chùa Hang (Trà Vinh)", "Chùa Vàm Rây", "Chùa Cò Nodol",
         "Bảo tàng Văn hóa Khmer", "Cồn Chim", "Đền thờ Bác Hồ Trà Vinh",
         "Khu lưu niệm Nguyễn Đình Chiểu", "Đền thờ Nguyễn Thị Định", "Sân chim Vàm Hồ",
         "Cồn Quy", "Di tích Đồng Khởi"],
        ["Bánh tét Trà Cuốn", "Bún nước lèo Trà Vinh", "Kẹo dừa Bến Tre",
         "Chôm chôm Vĩnh Long",
         "Cá tai tượng chiên xù", "Bánh xèo hến", "Bưởi Năm Roi Bình Minh",
         "Khoai lang Bình Tân", "Cháo ám Trà Vinh", "Bún suông", "Dừa sáp Cầu Kè",
         "Bánh canh Bến Có", "Cơm dừa Bến Tre", "Bánh tráng Mỹ Lồng",
         "Bánh phồng Sơn Đốc", "Đuông dừa", "Bánh canh bột xắt"],
        ["Đi xuồng ba lá", "Du thuyền sông Cổ Chiên",
         "Tham quan lò kẹo dừa", "Vườn trái cây Vĩnh Long",
         "Khu du lịch Vinh Sang", "Khu du lịch Lan Vương", "Làng hoa Chợ Lách",
         "Đi xe ngựa Bến Tre", "Vườn trái cây Cái Mơn", "Biển Thạnh Phú",
         "Lễ hội Ok Om Bok Trà Vinh", "Nghe đờn ca tài tử Cồn Phụng"],
        ["Homestay Cù lao An Bình"],
    ),
    "Đồng Tháp": _d(
        NAM, ["Tiền Giang", "Mỹ Tho", "Sa Đéc", "Cái Bè", "Tràm Chim",
         "Cao Lãnh", "Gò Công", "Lai Vung", "Tháp Mười"],
        ["Vườn quốc gia Tràm Chim", "Làng hoa Sa Đéc", "Khu du lịch Gáo Giồng",
         "Khu di tích Xẻo Quýt", "Cồn Thới Sơn", "Chùa Vĩnh Tràng",
         "Chợ nổi Cái Bè",
         "Lăng cụ Phó bảng Nguyễn Sinh Sắc", "Nhà cổ Huỳnh Thủy Lê",
         "Chùa Kiến An Cung", "Khu di tích Gò Tháp", "Chùa Phước Kiển (Chùa Lá Sen)",
         "Đồng sen Tháp Mười", "Làng cổ Đông Hòa Hiệp", "Nhà Đốc Phủ Hải",
         "Lăng Hoàng Gia Gò Công", "Di tích Rạch Gầm - Xoài Mút", "Di tích Ấp Bắc",
         "Trại rắn Đồng Tâm", "Nhà cổ Ba Đức", "Nhà thờ Cái Bè"],
        ["Hủ tiếu Mỹ Tho", "Nem Lai Vung", "Cá lóc nướng trui",
         "Xoài cát Hòa Lộc",
         "Hủ tiếu Sa Đéc", "Bánh xèo Cao Lãnh", "Lẩu cá linh bông điên điển",
         "Chuột đồng quay lu", "Cơm gói lá sen", "Hạt sen Tháp Mười",
         "Quýt hồng Lai Vung", "Xoài Cao Lãnh", "Bún gỏi già Mỹ Tho",
         "Mắm tôm chà Gò Công", "Bánh giá Chợ Giồng", "Vú sữa Lò Rèn",
         "Sầu riêng Cai Lậy"],
        ["Đi xuồng Cồn Thới Sơn", "Nghe đờn ca tài tử", "Vườn trái cây Cái Bè",
         "Biển Tân Thành", "Cù lao Tân Phong", "Vườn quýt hồng Lai Vung",
         "Khu du lịch Phương Nam", "Festival Hoa Sa Đéc", "Làng chiếu Định Yên",
         "Đi xuồng ngắm sếu Tràm Chim", "Làng bột Sa Đéc",
         "Khu du lịch Happy Land Hùng Thy"],
        ["Mekong Lodge", "Homestay Cái Bè",
         "Mekong Riverside Boutique Resort"],
    ),
    "An Giang": _d(
        NAM, ["Kiên Giang", "Phú Quốc", "Rạch Giá", "Hà Tiên", "Châu Đốc",
              "Trà Sư",
         "Nam Du", "Long Xuyên", "Tịnh Biên", "Tri Tôn", "Hòn Sơn"],
        ["Bãi Sao", "Bãi Dài", "Làng chài Hàm Ninh", "Cáp treo Hòn Thơm",
         "Núi Sam", "Miếu Bà Chúa Xứ", "Rừng tràm Trà Sư", "Núi Cấm",
         "Mũi Nai Hà Tiên",
         "Nhà tù Phú Quốc", "Dinh Cậu", "Suối Tranh", "Vườn quốc gia Phú Quốc",
         "Chùa Hộ Quốc", "Hòn Móng Tay", "Hòn Mây Rút", "Quần đảo Nam Du", "Hòn Sơn",
         "Quần đảo Hải Tặc", "Hòn Phụ Tử", "Thạch Động", "Lăng Mạc Cửu",
         "Đình Nguyễn Trung Trực", "Vườn quốc gia U Minh Thượng", "Lăng Thoại Ngọc Hầu",
         "Chùa Tây An", "Chùa Hang Châu Đốc", "Khu lưu niệm Bác Tôn",
         "Khu di tích Óc Eo", "Nhà mồ Ba Chúc", "Đồi Tức Dụp", "Hồ Tà Pạ",
         "Chợ nổi Long Xuyên", "Thánh đường Mubarak"],
        ["Gỏi cá trích", "Bún quậy", "Nhum biển", "Hải sản tươi sống",
         "Bún cá Châu Đốc", "Mắm Châu Đốc",
         "Bún kèn Phú Quốc", "Còi biên mai nướng", "Ghẹ Hàm Ninh", "Nước mắm Phú Quốc",
         "Rượu sim Phú Quốc", "Tiêu Phú Quốc", "Nấm tràm", "Bún cá Kiên Giang",
         "Bánh canh ghẹ", "Bánh thốt nốt", "Lẩu mắm Châu Đốc", "Bò cạp Bảy Núi",
         "Gà đốt Ô Thum", "Cơm tấm Long Xuyên", "Tung lò mò", "Cháo bò Tri Tôn",
         "Xôi xiêm Hà Tiên"],
        ["VinWonders Phú Quốc", "Grand World Phú Quốc", "Vinpearl Safari",
         "Chợ đêm Dinh Cậu", "Sun World Hòn Thơm", "Chèo xuồng rừng tràm Trà Sư",
         "Cầu Hôn Phú Quốc", "Thị trấn Hoàng Hôn", "Bãi Khem", "Bãi Trường",
         "Bãi Ông Lang", "Câu mực đêm Phú Quốc", "Lặn ngắm san hô Phú Quốc",
         "Show Tinh hoa Việt Nam", "Chợ Tịnh Biên", "Chợ Châu Đốc", "Cáp treo Núi Sam",
         "Cáp treo Núi Cấm", "Lễ hội đua bò Bảy Núi", "Lễ hội Vía Bà Chúa Xứ",
         "Làng Chăm Châu Giang", "Biển Hòn Chông", "Chợ đêm Hà Tiên"],
        ["JW Marriott Phú Quốc Emerald Bay", "Vinpearl Resort & Spa Phú Quốc",
         "Salinda Resort Phú Quốc", "InterContinental Phu Quoc Long Beach",
         "Premier Village Phu Quoc Resort", "La Veranda Resort Phú Quốc",
         "Fusion Resort Phú Quốc", "Victoria Núi Sam Lodge"],
    ),
    "Cà Mau": _d(
        NAM, ["Bạc Liêu", "Đất Mũi", "U Minh",
         "Năm Căn", "Sông Đốc", "Gành Hào"],
        ["Mũi Cà Mau", "Vườn quốc gia U Minh Hạ", "Hòn Đá Bạc",
         "Nhà Công tử Bạc Liêu", "Vườn chim Bạc Liêu", "Chùa Xiêm Cán",
         "Hòn Khoai", "Đầm Thị Tường", "Rừng đước Năm Căn",
         "Khu tưởng niệm Bác Hồ Cà Mau", "Chùa Monivongsa Bopharam",
         "Biểu tượng con tàu Mũi Cà Mau", "Nhà thờ Tắc Sậy", "Phật Bà Nam Hải",
         "Tháp cổ Vĩnh Hưng", "Khu lưu niệm Cao Văn Lầu",
         "Quảng trường Hùng Vương Bạc Liêu", "Đồng hồ Thái Dương",
         "Đền thờ Bác Hồ Châu Thới", "Vườn nhãn cổ Bạc Liêu"],
        ["Cua Cà Mau", "Bánh tằm bì", "Mật ong U Minh", "Lẩu mắm",
         "Ba khía Rạch Gốc", "Cá thòi lòi nướng muối ớt", "Tôm khô Rạch Gốc",
         "Vọp nướng mỡ hành", "Lẩu cá kèo", "Bún bò cay Bạc Liêu",
         "Bánh củ cải Bạc Liêu", "Bánh xèo Giồng Nhãn", "Bún nước lèo Bạc Liêu",
         "Bồn bồn chua", "Cá lóc nướng trui", "Chuối khô Trần Hợi"],
        ["Cột mốc tọa độ quốc gia GPS 0001", "Cánh đồng điện gió Bạc Liêu",
         "Chèo xuồng rừng tràm U Minh",
         "Bãi Khai Long", "Khu du lịch Nhà Mát", "Nhà hát Ba Nón Lá",
         "Đi vỏ lãi rừng Đất Mũi", "Gác kèo ong U Minh", "Lễ hội Nghinh Ông Sông Đốc",
         "Nghe đờn ca tài tử Bạc Liêu", "Cánh đồng muối Bạc Liêu"],
        ["Homestay Đất Mũi"],
    ),
}

# ==================== GIÁ GỢI Ý ====================
# Đơn vị: nghìn đồng cho một người. Muốn sửa giá thì sửa ở đây.

# Giá tra trên mạng tháng 12/2026: "tên": (thấp, cao, tính theo)
PRICE_CHECKED = {
    # Hà Nội, miền Bắc
    "Phở Thìn": (70, 130, "tô phở, tùy cỡ"), "Bún chả Hương Liên": (60, 80, "suất"),
    "Cà phê trứng Giảng": (35, 60, "ly"),
    "Văn Miếu Quốc Tử Giám": (30, 70, "vé"), "Hoàng thành Thăng Long": (30, 30, "vé"),
    "Lăng Chủ tịch Hồ Chí Minh": (0, 0, ""), "Đền Ngọc Sơn": (30, 40, "vé"),
    "Nhà tù Hỏa Lò": (30, 50, "vé"), "Bảo tàng Dân tộc học Việt Nam": (40, 40, "vé"),
    "Bảo tàng Lịch sử Quân sự Việt Nam": (30, 40, "vé"), "Chùa Hương": (130, 180, "vé và đò"),
    "Vườn quốc gia Ba Vì": (40, 60, "vé"), "Thành Cổ Loa": (10, 10, "vé"),
    "Chùa Thầy": (15, 15, "vé"), "Chùa Tây Phương": (10, 10, "vé"),
    "Làng cổ Đường Lâm": (20, 20, "vé"), "Công viên Thủ Lệ": (10, 30, "vé"),
    "Múa rối nước Thăng Long": (100, 185, "vé"), "Thiên Sơn Suối Ngà": (150, 150, "vé"),
    "Vườn quốc gia Cát Bà": (40, 80, "vé"), "Vịnh Lan Hạ": (30, 50, "vé, chưa gồm tàu"),
    "Cột cờ Lũng Cú": (25, 25, "vé"), "Dinh thự họ Vương": (20, 20, "vé"),
    "Khu di tích Tân Trào": (20, 20, "vé"),
    "Fansipan": (800, 850, "vé cáp treo khứ hồi"),
    "Cáp treo Fansipan": (800, 850, "vé cáp treo khứ hồi"),
    "Bản Cát Cát": (70, 150, "vé"), "Thác Bạc": (20, 40, "vé"), "Bản Tả Van": (70, 70, "vé"),
    "Bản Tả Phìn": (20, 20, "vé"), "Khu du lịch Hàm Rồng": (70, 90, "vé"),
    "Hồ Ba Bể": (25, 46, "vé, chưa gồm thuyền"), "Vườn quốc gia Ba Bể": (25, 46, "vé"),
    "Động Hua Mạ": (25, 25, "vé"), "Hồ Núi Cốc": (120, 130, "vé"),
    "Khu du lịch hồ Núi Cốc": (120, 130, "vé"), "Đền Hùng": (10, 10, "vé"),
    "Thiền viện Trúc Lâm Tây Thiên": (200, 240, "vé cáp treo"),
    "Suối khoáng Kim Bôi": (65, 65, "vé"),
    "Vịnh Hạ Long": (260, 310, "vé tuyến ban ngày, chưa gồm tàu"),
    "Đảo Tuần Châu": (350, 400, "vé"), "Yên Tử": (280, 350, "vé cáp treo khứ hồi"),
    "Sun World Hạ Long": (380, 380, "vé"), "Cáp treo Nữ Hoàng": (380, 380, "vé"),
    "Tràng An": (250, 300, "vé gồm đò"), "Chèo thuyền Tràng An": (250, 300, "vé gồm đò"),
    "Tam Cốc - Bích Động": (120, 250, "vé"), "Cố đô Hoa Lư": (20, 20, "vé"),
    "Phố cổ Hoa Lư": (0, 0, ""), "Chùa Bái Đính": (100, 150, "vé xe điện"),
    "Vườn quốc gia Cúc Phương": (60, 60, "vé"), "Xem linh trưởng Cúc Phương": (60, 60, "vé"),
    "Đầm Vân Long": (50, 100, "vé"), "Hang Múa": (100, 150, "vé"),
    "Leo Hang Múa": (100, 150, "vé"), "Đầm sen Hang Múa": (100, 150, "vé"),
    "Nhà thờ đá Phát Diệm": (0, 0, ""), "Phủ Dầy": (0, 0, ""), "Đền Trần Nam Định": (0, 0, ""),
    "Chùa Địa Tạng Phi Lai": (0, 0, ""), "Thung Nham": (100, 150, "vé"),
    "Tuyệt Tình Cốc (Động Am Tiên)": (100, 100, "vé"),
    "Chùa Tam Chúc": (250, 300, "vé thuyền, xe điện"),
    "Khu du lịch Tam Chúc": (250, 300, "vé thuyền, xe điện"),
    "Suối khoáng Kênh Gà": (350, 500, "vé"),
    "Thác Bản Giốc": (45, 45, "vé"), "Động Ngườm Ngao": (30, 40, "vé"),
    "Khu di tích Pác Bó": (20, 25, "vé"), "Hang Pác Bó": (20, 25, "vé"),
    "Chùa Tam Thanh": (20, 20, "vé"), "Động Nhị Thanh": (20, 20, "vé"),
    "Đồi A1": (15, 15, "vé"), "Hầm Đờ Cát": (15, 15, "vé"),
    "Bảo tàng Chiến thắng Điện Biên Phủ": (15, 15, "vé"),
    "Sở chỉ huy Mường Phăng": (15, 15, "vé"),
    "Nhà tù Sơn La": (30, 30, "vé"), "Thác Dải Yếm": (10, 50, "vé"),
    "Rừng thông Bản Áng": (30, 30, "vé"), "Thung lũng mận Nà Ka": (20, 20, "vé"),
    "Happy Land Mộc Châu": (20, 30, "vé"),
    # Miền Trung, Tây Nguyên
    "Thành nhà Hồ": (20, 20, "vé"), "Suối cá thần Cẩm Lương": (20, 20, "vé"),
    "Khu di tích Lam Kinh": (10, 10, "vé"), "Sun World Sầm Sơn": (100, 100, "vé"),
    "VinWonders Cửa Hội": (100, 100, "vé"),
    "Động Phong Nha": (150, 150, "vé, chưa gồm thuyền"), "Động Tiên Sơn": (80, 80, "vé"),
    "Động Thiên Đường": (250, 250, "vé"), "Suối nước Moọc": (80, 80, "vé"),
    "Zipline Sông Chày": (370, 370, "vé"), "Địa đạo Vịnh Mốc": (40, 50, "vé"),
    "Cầu Hiền Lương - sông Bến Hải": (40, 40, "vé"), "Nhà tù Lao Bảo": (20, 20, "vé"),
    "Sân bay Tà Cơn": (20, 20, "vé"),
    "Đại Nội Huế": (200, 200, "vé"), "Lăng Khải Định": (150, 150, "vé"),
    "Lăng Tự Đức": (150, 150, "vé"), "Lăng Minh Mạng": (150, 150, "vé"),
    "Lăng Gia Long": (150, 150, "vé"), "Điện Hòn Chén": (50, 50, "vé"),
    "Đàn Nam Giao": (50, 50, "vé"), "Bảo tàng Cổ vật Cung đình Huế": (50, 50, "vé"),
    "Vườn quốc gia Bạch Mã": (60, 60, "vé"), "Làng cổ Phước Tích": (30, 30, "vé"),
    "Nhà vườn An Hiên": (35, 35, "vé"), "Cầu ngói Thanh Toàn": (20, 20, "vé nhà trưng bày"),
    "Suối Voi": (50, 50, "vé"), "Nghe ca Huế trên sông Hương": (100, 100, "vé"),
    "Suối khoáng nóng Thanh Tân": (160, 760, "vé tùy dịch vụ"),
    "Bà Nà Hills": (750, 1000, "vé cáp treo"), "Cầu Vàng": (750, 1000, "vé cáp treo Bà Nà"),
    "Ngũ Hành Sơn": (40, 40, "vé"), "Bảo tàng Điêu khắc Chăm": (40, 40, "vé"),
    "Asia Park": (200, 200, "vé"),
    "Phố cổ Hội An": (20, 20, "điểm tham quan"), "Chùa Cầu": (20, 20, "vé"),
    "Hội quán Phúc Kiến": (20, 20, "vé"), "Nhà cổ Tấn Ký": (20, 20, "vé"),
    "Thánh địa Mỹ Sơn": (40, 100, "vé"), "Cù Lao Chàm": (70, 70, "vé, chưa gồm tàu"),
    "Tháp Chăm Khương Mỹ": (20, 20, "vé"), "Làng gốm Thanh Hà": (35, 35, "vé"),
    "Làng rau Trà Quế": (35, 35, "vé"), "Làng mộc Kim Bồng": (0, 0, ""),
    "Rừng dừa Bảy Mẫu": (30, 30, "vé, chưa gồm thuyền thúng"),
    "Đi thuyền thúng Cẩm Thanh": (90, 130, "lượt, đi 2 người một thuyền"),
    "Show Ký ức Hội An": (420, 1200, "vé tùy hạng"),
    "VinWonders Nam Hội An": (450, 450, "vé"),
    "Bánh mì Phượng": (35, 45, "ổ"), "Cao lầu Hội An": (30, 50, "tô"),
    "Mì Quảng": (25, 70, "tô"), "Cơm gà Hội An": (45, 70, "đĩa"),
    "Eo Gió": (25, 25, "vé"), "Kỳ Co": (60, 60, "vé, chưa gồm cano"),
    "Tháp Đôi": (8, 20, "vé"), "Tháp Bánh Ít": (7, 20, "vé"),
    "Bảo tàng Quang Trung": (15, 20, "vé"), "Hầm Hô": (20, 20, "vé"),
    "Tháp Bà Ponagar": (22, 22, "vé"), "Hòn Chồng": (22, 22, "vé"),
    "Viện Hải dương học": (40, 40, "vé"), "Bảo tàng Yersin": (20, 20, "vé"),
    "Hòn Mun": (22, 22, "vé, chưa gồm tàu"), "Hòn Tằm": (120, 560, "vé tùy gói"),
    "Đảo Bình Hưng": (30, 30, "vé, chưa gồm tàu"), "Hang Rái": (20, 20, "vé"),
    "Tháp Po Klong Garai": (20, 20, "vé"), "Vinpearl Land Nha Trang": (500, 880, "vé"),
    "Tắm bùn khoáng Tháp Bà": (100, 200, "vé"), "Hòn Lao (Đảo Khỉ)": (120, 180, "vé"),
    "Suối Hoa Lan": (140, 220, "vé"), "Thác Yang Bay": (100, 120, "vé"),
    "Suối Ba Hồ": (50, 50, "vé"), "Biển Dốc Lết": (20, 50, "vé"),
    "Vườn nho Ba Mọi": (15, 15, "vé"),
    "Thung lũng Tình Yêu": (100, 250, "vé"), "Dinh Bảo Đại": (30, 90, "vé"),
    "Thác Datanla": (30, 50, "vé"), "Máng trượt Datanla": (60, 150, "vé"),
    "Thác Prenn": (30, 50, "vé"), "Thác Pongour": (10, 20, "vé"), "Thác Voi": (20, 20, "vé"),
    "Đỉnh Langbiang": (30, 50, "vé, chưa gồm xe jeep"), "Hồ Than Thở": (20, 20, "vé"),
    "Biệt thự Hằng Nga (Crazy House)": (40, 60, "vé"), "Ga Đà Lạt": (5, 5, "vé"),
    "Vườn quốc gia Bidoup - Núi Bà": (20, 20, "vé"), "Làng Cù Lần": (60, 100, "vé"),
    "Vườn hoa thành phố Đà Lạt": (50, 100, "vé"), "Cáp treo Đà Lạt": (70, 100, "vé khứ hồi"),
    "Đường hầm Đất Sét": (60, 90, "vé"), "Làng hoa Vạn Thành": (40, 40, "vé"),
    "Đồi Mộng Mơ": (50, 250, "vé"), "Tháp Chàm Pôshanu": (10, 10, "vé"),
    "Hải đăng Kê Gà": (50, 60, "vé và tàu"), "Bàu Trắng": (10, 10, "vé, chưa gồm xe jeep"),
    "Núi Tà Cú": (250, 270, "vé và cáp treo"),
    "Buôn Đôn": (40, 50, "vé"), "Thác Dray Nur": (30, 30, "vé"),
    "Bảo tàng Đắk Lắk": (20, 30, "vé"), "Nhà đày Buôn Ma Thuột": (4, 20, "vé"),
    "Gành Đá Đĩa": (20, 22, "vé"), "Mũi Điện (Đại Lãnh)": (10, 20, "vé"),
    "Đón bình minh Mũi Điện": (10, 20, "vé"), "Bãi Xép Phú Yên": (20, 20, "vé"),
    # Miền Nam
    "Bánh mì Huỳnh Hoa": (78, 83, "ổ"), "Cơm tấm Sài Gòn": (40, 90, "đĩa"),
    "Bánh xèo 46A": (40, 100, "cái"), "Hủ tiếu Nam Vang": (40, 85, "tô"),
    "Bún riêu Sài Gòn": (40, 70, "tô"), "Gỏi cuốn": (25, 60, "phần 3 cuốn"),
    "Bánh tráng trộn": (20, 40, "phần"),
    "Dinh Độc Lập": (40, 65, "vé"), "Bảo tàng Chứng tích Chiến tranh": (40, 40, "vé"),
    "Bảo tàng Mỹ thuật TP.HCM": (30, 30, "vé"), "Bitexco Financial Tower": (100, 100, "vé Skydeck"),
    "Địa đạo Củ Chi": (20, 110, "vé"), "Landmark 81": (810, 810, "vé đài quan sát"),
    "Suối Tiên": (90, 120, "vé"), "Đầm Sen": (100, 240, "vé"),
    "Thảo Cầm Viên Sài Gòn": (50, 50, "vé"), "Đại Nam Văn Hiến": (100, 200, "vé"),
    "Múa rối nước Rồng Vàng": (350, 350, "vé"), "Bạch Dinh": (5, 15, "vé"),
    "Khu du lịch Hồ Mây": (300, 400, "vé"), "Suối khoáng nóng Bình Châu": (150, 240, "vé"),
    "Chợ nổi Cái Răng": (100, 175, "lượt, thuyền ghép"),
    "Làng du lịch Mỹ Khánh": (80, 99, "vé"),
    "Chùa Dơi (Sóc Trăng)": (10, 20, "vé xe điện"),
    "Khu du lịch Bửu Long": (120, 120, "vé"), "Suối Mơ": (80, 100, "vé"),
    "Khu du lịch Bò Cạp Vàng": (50, 60, "vé"), "Thác Đá Hàn": (80, 100, "vé"),
    "Thác Giang Điền": (115, 159, "vé"),
    "Cáp treo Núi Bà Đen": (150, 200, "vé"), "Sun World Núi Bà Đen": (150, 200, "vé"),
    "Làng nổi Tân Lập": (45, 100, "vé"), "Chèo xuồng rừng tràm Tân Lập": (45, 100, "vé"),
    "Tòa thánh Cao Đài": (0, 0, ""),
    "Vườn quốc gia Tràm Chim": (20, 40, "vé, chưa gồm xuồng"),
    "Khu di tích Xẻo Quýt": (5, 20, "vé"), "Khu du lịch Gáo Giồng": (10, 10, "vé"),
    "Nhà cổ Huỳnh Thủy Lê": (15, 20, "vé"), "Trại rắn Đồng Tâm": (25, 30, "vé"),
    "Cồn Thới Sơn": (50, 130, "tour"), "Đi xuồng Cồn Thới Sơn": (50, 130, "tour"),
    "VinWonders Phú Quốc": (910, 910, "vé"), "Grand World Phú Quốc": (0, 0, ""),
    "Show Tinh hoa Việt Nam": (300, 300, "vé"), "Cầu Hôn Phú Quốc": (50, 100, "vé"),
    "Sun World Hòn Thơm": (600, 850, "vé"), "Cáp treo Hòn Thơm": (600, 850, "vé khứ hồi"),
    "Nhà tù Phú Quốc": (0, 0, ""), "Dinh Cậu": (0, 0, ""), "Chùa Hộ Quốc": (0, 0, ""),
    "Làng chài Hàm Ninh": (0, 0, ""), "Suối Tranh": (10, 10, "vé"),
    "Núi Cấm": (10, 50, "vé, chưa gồm cáp treo"), "Cáp treo Núi Cấm": (200, 200, "vé"),
    "Thạch Động": (5, 20, "vé"), "Mũi Nai Hà Tiên": (10, 50, "vé"),
    "Nhà Công tử Bạc Liêu": (20, 30, "vé"), "Mũi Cà Mau": (10, 30, "vé"),
    "Hòn Đá Bạc": (20, 25, "vé"), "Vườn quốc gia U Minh Hạ": (10, 10, "vé"),
}

# Giá ước tính theo từ khóa trong tên, xét lần lượt từ trên xuống.
# Mỗi dòng: "từ khóa|từ khóa": (thấp, cao, tính theo)
# Có dấu ^ ở đầu thì tên phải bắt đầu bằng từ khóa đó.
PRICE_RULES = {
    "food": {
        "phở lệ": (80, 110, "tô"), "súp cua": (20, 50, "chén"), "thịt chua": (40, 90, "hộp mua về"),
        "tôm hùm": (500, 1200, "phần"), "yến sào": (50, 150, "chén"),
        "nhung hươu": (300, 800, "phần mua về"), "gà đông tảo": (300, 600, "người, ăn theo nhóm"),
        "cá kho làng vũ đại": (150, 300, "người, mua niêu về"),
        "sá sùng": (150, 300, "phần"), "cua huỳnh đế": (400, 900, "phần"),
        "cua cà mau|^ghẹ|cù kỳ|sam biển": (150, 350, "phần"),
        "cà phê chồn": (100, 260, "ly"), "cà phê|sữa đậu nành|sữa bò|atisô": (15, 50, "ly"),
        "lẩu": (100, 250, "người"), "hải sản|^mực|^ngán|nhum|còi biên|sò huyết|vọp": (100, 300, "phần"),
        "cá hồi": (150, 300, "người"),
        "bánh canh ghẹ|bánh canh cua": (45, 90, "tô"),
        "bánh mì xíu mại": (20, 40, "phần"), "bánh mì": (20, 45, "ổ"),
        "phở cuốn": (50, 90, "phần"), "nem nướng|bánh tráng cuốn|bún đậu": (45, 90, "phần"),
        "chả cá lã vọng": (120, 200, "suất"), "bún chìa": (60, 100, "tô"),
        "bánh hỏi heo quay": (60, 120, "phần"),
        "^phở|^bún|hủ tiếu|miến lươn|mì quảng|cao lầu|cháo|súp|bánh canh|bánh đa cua|canh cá|bò kho|bánh tằm":
            (35, 70, "tô"),
        "cơm lam gà nướng|gà nướng cơm lam|gà nướng|gà đốt|gà đồi|gà đen|gà sáu ngón|vịt":
            (100, 200, "người"),
        "cơm lam|cơm cháy|cơm dừa": (20, 60, "phần"), "cơm hến": (15, 35, "tô"),
        "^cơm": (45, 90, "đĩa"), "xôi": (15, 40, "phần"), "sủi cảo|hoành thánh": (50, 90, "phần"),
        "chè thái nguyên|chè shan": (100, 300, "phần mua về"), "chè lam": (20, 50, "gói"),
        "^chè|^kem": (15, 45, "phần"), "^chả mực": (90, 200, "phần"),
        "bánh cuốn chả mực": (50, 80, "đĩa"),
        "bánh xèo tôm nhảy|bánh xèo mực|bánh xèo": (35, 90, "phần"),
        "bánh cuốn|bánh ướt|bánh khoái|bánh khọt|bánh căn|bánh bèo|bánh lọc|bánh đập|bánh mướt|bánh ép"
        "|bánh ram|ram|bánh hỏi|bánh cống|bánh củ cải|bánh tôm|bánh bao bánh vạc|bánh khoai|bánh giá"
        "|bánh gật gù|bánh áp chao|nem cua bể|bánh xíu páo|bánh cao sằng|bánh tai|bánh quai vạc|bánh khúc"
        "|bánh tẻ": (25, 60, "phần"),
        "bánh tráng nướng|bột chiên|phá lấu|thắng dền|coóng phù|bánh coóng phù|bánh đúc|giá bể|^hến|^don"
        "|đậu phụ|bánh trứng kiến|súp cua|chuối khô|khoai|mèn mén|bánh tam giác mạch": (20, 50, "phần"),
        "bánh tráng|bánh phồng|bánh đa|bánh rế|muối tôm|mắc mật|mác mật|chẩm chéo|tương|cà pháo|nhút"
        "|rau sắn|bồn bồn|quế|^tỏi": (20, 60, "phần mua về"),
        "^bánh|^kẹo|mè xửng|phi cầu|cốm|mứt": (30, 80, "hộp mua về"),
        "rượu cần": (50, 100, "người"), "rượu": (60, 200, "chai mua về"),
        "mật ong|^hạt|^tiêu|nước mắm|^gạo|miến dong|mì gạo|^mắm|tôm chua|ba khía|cá thính"
        "|nấm tràm|dừa sáp": (60, 200, "phần mua về"),
        "tôm khô|lạp xưởng|thịt trâu gác bếp|thịt lợn gác bếp|bò một nắng|nem bùi": (150, 400, "phần mua về"),
        "sầu riêng": (80, 200, "kg"),
        "^cam|^bưởi|^vải|^nhãn|^mận|^xoài|^quýt|chôm chôm|^hồng|^na|^dâu|^nho|^táo|thanh long|mãng cầu|vú sữa"
        "|dưa hấu|^chuối": (25, 80, "kg"),
        "nem|tré|thịt chua|ruốc|chả tôm|chả gà|chả rươi|chả cá": (40, 120, "phần"),
        "gỏi|vả trộn|nộm|rau|măng|cải mèo|ngọn su su|cà đắng|rêu": (40, 100, "đĩa"),
        "ốc|đuông|dế|bò cạp": (50, 130, "phần"),
        "dê|bê|bò|cừu|heo|lợn|dông|chuột|thắng cố|nậm pịa|khâu nhục|đồ nướng|tung lò mò|lam nhọ"
        "|ếch|canh thụt|canh": (80, 200, "người"),
        "cá|pa pỉnh": (80, 200, "người"),
    },
    "attractions": {
        "hồ hoàn kiếm|^hồ tây|hồ con rùa|hồ xuân hương|hồ tuyền lâm": (0, 0, ""),
        "sơn đoòng": (70000, 80000, "tour nhiều ngày"), "hang én": (7000, 9000, "tour 2 ngày"),
        "hang va": (7000, 9000, "tour 2 ngày"), "tú làn": (1800, 6000, "tour"),
        "thác k50": (1500, 2500, "tour trekking"), "nhà tù côn đảo": (40, 60, "vé"),
        "đỉnh pu si lung|đỉnh bạch mộc|đỉnh tả liên|đỉnh putaleng|pha luông": (1500, 3000, "tour leo núi"),
        "sông nho quế|hẻm tu sản": (100, 150, "vé thuyền"),
        "đảo ti tốp|hang sửng sốt|động thiên cung|hang đầu gỗ|hòn trống mái hạ long|làng chài cửa vạn"
        "|vịnh bái tử long": (260, 310, "vé tuyến vịnh, chưa gồm tàu"),
        "^đảo lý sơn|^đảo cô tô|^đảo quan lạn|^đảo cồn cỏ|^đảo phú quý|nam du|hải tặc|^hòn sơn"
        "|hòn khoai": (200, 700, "vé tàu cao tốc một chiều"),
        "^đảo|hòn móng|hòn mây|cù lao xanh|điệp sơn|hòn yến|hòn nưa": (50, 250, "vé tàu"),
        "núi bà đen": (150, 200, "vé cáp treo"), "rừng tràm trà sư": (100, 200, "vé và xuồng"),
        "bảo tàng thế giới cà phê": (75, 150, "vé"), "cầu kính rồng mây": (300, 400, "vé"),
        "bảo tàng|nhà tù|nhà lao|nhà đày|ngục|địa đạo|khám lớn|căn cứ|^dinh": (0, 40, "vé"),
        "vườn quốc gia|khu bảo tồn|^rừng|vườn chim|sân chim": (20, 60, "vé"),
        "^động|^hang|^thác|ngũ động": (20, 60, "vé"),
        "chợ nổi": (100, 200, "lượt, thuyền ghép"), "^cù lao|^cồn": (50, 150, "lượt đò, tour"),
        "khu du lịch": (20, 100, "vé"), "^tháp|^thành": (0, 20, "vé"),
        "nhà cổ|dinh thự|nhà trăm cột|làng cổ|nhà đốc": (0, 40, "vé"),
        "biển hồ": (0, 20, "vé"),
        "hồ tà đùng|tà xùa|sống lưng|hồ lắk|hồ ba bể": (0, 100, "vé, dịch vụ"),
        "^vịnh|^đầm|^phá|^hồ|^suối": (0, 50, "vé, dịch vụ"),
        "": (0, 0, ""),
    },
    "entertainment": {
        "mộc châu island|cầu kính bạch long": (300, 650, "vé"),
        "^lễ hội|^hội|^festival|^chợ|^phố|^cầu|^quảng trường": (0, 0, ""),
        "vinpearl safari": (650, 750, "vé"), "vinwonders|sun world": (300, 800, "vé"),
        "săn mây|sống lưng": (0, 100, "vé, dịch vụ"),
        "du thuyền ngủ đêm": (2250, 3700, "đêm"), "zoo safari": (200, 300, "vé"),
        "lặn": (400, 900, "lượt"), "dù lượn": (1200, 2200, "lượt bay"),
        "lướt ván diều": (1000, 2000, "buổi học"),
        "trekking putaleng|trekking tây côn|tà năng": (1500, 3000, "tour"),
        "trekking tú làn": (1800, 6000, "tour"), "trekking": (200, 600, "người, thuê hướng dẫn"),
        "núi thần tài": (400, 600, "vé"), "yoko onsen": (400, 900, "vé"),
        "i resort": (150, 400, "vé"), "hòa phú thành": (150, 400, "vé"),
        "ozo treetop": (300, 450, "vé"), "hang tối": (250, 450, "vé"),
        "cầu kính rồng mây": (300, 400, "vé"), "lotte observation": (200, 300, "vé"),
        "câu mực": (300, 450, "tour"), "kayak": (100, 250, "lượt"),
        "tàu hỏa leo núi": (100, 200, "vé"), "tắm lá thuốc": (100, 200, "lượt"),
        "suối khoáng|nước khoáng|suối nước nóng": (50, 200, "vé"),
        "cáp treo": (150, 300, "vé"), "buýt sông": (15, 15, "vé"), "metro": (7, 20, "vé"),
        "xem thú đêm": (200, 350, "vé"),
        "đi thuyền sông nho quế": (100, 150, "vé"),
        "^chèo|chèo thuyền|đi xuồng|đi thuyền|du thuyền|đi vỏ lãi|đi xe ngựa|thả đèn": (50, 200, "lượt"),
        "xem võ|rối nước|^nghe|^hát|làng chèo": (0, 150, "vé"),
        "đạp xe|trượt cát": (30, 80, "lượt thuê"), "cắm trại": (100, 300, "đêm, thuê lều"),
        "gác kèo ong": (150, 350, "tour"), "vườn trái cây|làng bưởi|vườn quýt|vườn vải": (30, 100, "vé"),
        "hái chè|lò kẹo|fresh garden": (30, 120, "vé, dịch vụ"),
        "flamingo|ecopark|flc|novaworld": (0, 200, "vé, dịch vụ"),
        "khu du lịch|công viên kittyd|ecolodge|vườn cò|thác|đảo khỉ|suối": (20, 120, "vé"),
        "đảo hoa": (0, 100, "vé, dịch vụ"), "hòn khô|hòn nưa|đảo cái chiên": (100, 300, "vé tàu, tour"),
        "làng cà phê": (30, 80, "ly nước"),
        "": (0, 0, ""),
    },
    # Phòng đôi chia hai người
    "resorts": {
        "amanoi|six senses": (8000, 15000, "đêm, phòng đôi chia 2"),
        "intercontinental danang|four seasons|jw marriott phú quốc|banyan tree": (4000, 8000, "đêm, phòng đôi chia 2"),
        "intercontinental|jw marriott|park hyatt|reverie|sofitel|azerai|anantara|premier village"
        "|hyatt|tia wellness|naman|paradise cruise|mgallery|meliá hồ tràm": (1800, 4500, "đêm, phòng đôi chia 2"),
        "homestay|farmstay|khu sinh thái|lak resort": (150, 400, "đêm, phòng đôi chia 2"),
        "flc|mường thanh|lodge|garden|khu nghỉ dưỡng|sun spa|khu du lịch|casa marina|sea links"
        "|pao s|belvedere|hidden charm|hòn dấu|cồn khương|tented": (400, 1000, "đêm, phòng đôi chia 2"),
        "": (900, 2200, "đêm, phòng đôi chia 2"),
    },
}


def _has_word(name, word):
    """Tìm nguyên từ, để 'hang' không khớp nhầm với 'thang'."""
    if word.startswith("^"):
        return name.startswith(f" {word[1:]} ")
    return f" {word} " in name


def suggest_price(place, category):
    """Trả về (thấp, cao, tính theo, đã tra) - giá tính bằng đồng cho một người."""
    if place in PRICE_CHECKED:
        low, high, unit = PRICE_CHECKED[place]
        return low * 1000, high * 1000, unit, True
    name = " " + re.sub(r"[^\w]+", " ", place.lower()).strip() + " "
    for words, (low, high, unit) in PRICE_RULES.get(category, {}).items():
        if not words or any(_has_word(name, w) for w in words.split("|")):
            return low * 1000, high * 1000, unit, False
    return None


def price_text(price):
    """Ví dụ: '70.000 - 130.000 đ / tô phở'."""
    low, high, unit, _ = price
    if high == 0:
        return "Thường miễn phí vào cổng"
    amount = f"{high:,.0f} đ" if low == high else (
        f"{low:,.0f} - {high:,.0f} đ" if low else f"Miễn phí đến {high:,.0f} đ")
    return amount.replace(",", ".") + (f" / {unit}" if unit else "")


def price_middle(price):
    """Mức giữa, làm tròn 5.000 đ, để điền sẵn vào ô chi phí."""
    low, high = price[0], price[1]
    if low == high:
        return int(low)
    return int(round((low + high) / 2 / 5000) * 5000)


# ==================== PDF ====================
def _get_font():
    paths = [
        "C:/Windows/Fonts/arial.ttf",
        "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
        "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
        "/System/Library/Fonts/Supplemental/Arial.ttf",
    ]
    for p in paths:
        if os.path.exists(p):
            try:
                pdfmetrics.registerFont(TTFont("VNFont", p))
                return "VNFont"
            except Exception:
                pass
    return "Helvetica"

def export_trip_pdf(trip):
    if not HAS_REPORTLAB:
        return None
    font = _get_font()
    buf = BytesIO()
    c = canvas.Canvas(buf, pagesize=A4)
    width, height = A4
    y = height - 2 * cm

    def line(text, size=11):
        nonlocal y
        if y < 2 * cm:
            c.showPage()
            y = height - 2 * cm
        c.setFont(font, size)
        c.drawString(2 * cm, y, text)
        y -= size + 5

    line(f"CHUYẾN ĐI: {trip['name']}", 16)
    line(f"Địa điểm: {trip['destination']}", 12)
    line(f"Thời gian: {trip['start_date']} -> {trip['end_date']}", 12)
    line(f"Ngân sách: {trip.get('budget', 0):,.0f} VNĐ | Thành viên: {trip.get('members', 1)}", 12)
    y -= 10

    line("LỊCH TRÌNH", 14)
    schedule = trip.get("schedule", {})
    for day in sorted(schedule.keys()):
        line(f"--- {day} ---", 12)
        for a in sorted(schedule[day], key=lambda x: x.get("start_time", "")):
            line(f"  {a.get('start_time','')} - {a.get('end_time','')}: "
                 f"{a.get('name','')} @ {a.get('location','')}", 10)
    y -= 10

    line("CHI PHÍ", 14)
    expenses = trip.get("expenses", [])
    total = sum(e["amount"] for e in expenses)
    for e in expenses:
        line(f"  [{e['category']}] {e['note']}: {e['amount']:,.0f} VNĐ", 10)
    line(f"  TONG CONG: {total:,.0f} VNĐ", 11)

    c.save()
    buf.seek(0)
    return buf.getvalue()

# ==================== GIAO DIỆN ====================
# Bảng màu: xanh vịnh biển, đỏ đèn lồng, vàng lúa chín.
# Tranh phong cảnh vẽ bằng SVG ngay trong code nên không cần tải ảnh.

def _karst(x, base, w, h, color):
    """Một ngọn núi đá vôi kiểu Hạ Long."""
    return (
        f'<path fill="{color}" d="M{x - w * .5:.0f} {base}'
        f'C{x - w * .48:.0f} {base - h * .55:.0f} {x - w * .34:.0f} {base - h * .62:.0f} {x - w * .26:.0f} {base - h * .84:.0f}'
        f'C{x - w * .16:.0f} {base - h * 1.04:.0f} {x + w * .08:.0f} {base - h * 1.04:.0f} {x + w * .16:.0f} {base - h * .8:.0f}'
        f'C{x + w * .24:.0f} {base - h * .66:.0f} {x + w * .42:.0f} {base - h * .5:.0f} {x + w * .5:.0f} {base}Z"/>'
    )


def _cloud(x, y, s, opacity=.8):
    return (
        f'<g transform="translate({x} {y}) scale({s})" fill="#fff" opacity="{opacity}">'
        '<rect x="0" y="22" width="190" height="22" rx="11"/>'
        '<rect x="34" y="4" width="110" height="26" rx="13"/>'
        '<rect x="80" y="40" width="150" height="16" rx="8"/></g>'
    )


def _palm(x, y, s, flip=1):
    leaves = "".join(
        f'<path transform="rotate({a})" d="M0 0C34 -34 84 -30 112 14C78 -4 40 -4 0 0Z"/>'
        for a in (-165, -130, -88, -48, -10, 22)
    )
    return (
        f'<g transform="translate({x} {y}) scale({s * flip} {s})">'
        '<path d="M0 0C10 -90 26 -170 74 -246L88 -240C50 -170 34 -90 30 0Z" fill="#6B4A32"/>'
        f'<g transform="translate(82 -244)" fill="#14614F">{leaves}'
        '<circle cx="-6" cy="12" r="10" fill="#8A5A2B"/>'
        '<circle cx="12" cy="14" r="10" fill="#8A5A2B"/></g></g>'
    )


def _svg_vinh():
    """Vịnh Hạ Long lúc bình minh."""
    far = "".join(_karst(x, 400, w, h, "#8FB8AE") for x, w, h in (
        (90, 200, 120), (330, 170, 170), (560, 230, 110), (800, 160, 190),
        (1010, 210, 130), (1260, 190, 210), (1480, 240, 150)))
    mid = "".join(_karst(x, 418, w, h, "#3F8379") for x, w, h in (
        (190, 220, 150), (700, 190, 150), (1390, 200, 270), (1540, 230, 190)))
    near = "".join(_karst(x, 440, w, h, "#17504F") for x, w, h in (
        (-10, 250, 200), (880, 170, 130), (1590, 210, 290)))
    waves = "".join(
        f'<rect x="{(i * 263) % 1600}" y="{456 + (i * 37) % 138}" width="{60 + (i * 29) % 90}" '
        'height="4" rx="2" fill="#fff" opacity=".28"/>' for i in range(20))
    ribs = "".join(
        f'<path d="M{a} {b}L{c} {d}" stroke="#8E2A1A" stroke-width="3"/>'
        for a, b, c, d in ((4, -140, 74, -122), (4, -100, 90, -84), (4, -60, 98, -48),
                           (-12, -108, -66, -92), (-12, -70, -78, -58)))
    boat = (
        '<g transform="translate(1120 478) scale(1.15)">'
        '<path d="M2 -186C64 -160 100 -90 100 -26L2 -22Z" fill="#D8482C"/>'
        '<path d="M-10 -146C-54 -122 -80 -76 -84 -30L-10 -24Z" fill="#E8683F"/>'
        f'{ribs}<rect x="-6" y="-196" width="6" height="186" fill="#4A2D1E"/>'
        '<path d="M-116 -18H122L96 18C92 24 86 26 80 26H-74C-82 26 -88 22 -92 16Z" fill="#5A3523"/>'
        '<path d="M-116 -18H122L118 -10H-110Z" fill="#F2B33D"/>'
        '<rect x="-96" y="30" width="190" height="6" rx="3" fill="#D8482C" opacity=".35"/>'
        '<rect x="-60" y="44" width="130" height="5" rx="2" fill="#D8482C" opacity=".25"/></g>')
    return (
        '<defs><linearGradient id="a" x2="0" y2="1"><stop stop-color="#F6C667"/>'
        '<stop offset=".6" stop-color="#FBE3B5"/><stop offset="1" stop-color="#FDF1DC"/></linearGradient>'
        '<linearGradient id="b" x2="0" y2="1"><stop stop-color="#6DB3A6"/>'
        '<stop offset="1" stop-color="#1F6F6B"/></linearGradient></defs>'
        '<rect width="1600" height="600" fill="url(#a)"/>'
        '<circle cx="1105" cy="196" r="78" fill="#E8683F"/>'
        f'{_cloud(700, 90, .9)}{_cloud(1290, 60, 1.1)}{_cloud(250, 120, 1)}{far}{mid}'
        f'<rect y="400" width="1600" height="200" fill="url(#b)"/>{near}'
        f'<rect y="438" width="1600" height="162" fill="#1F6F6B" opacity=".45"/>{waves}{boat}')


def _svg_nui():
    """Ruộng bậc thang vùng cao."""
    greens = ("#8DBF5A", "#A9CB5E", "#D9C04F", "#F0C043", "#C9C552", "#7DB255",
              "#5B9A4C", "#3F8246")
    steps = "".join(
        f'<path fill="{c}" stroke="#FFF6D8" stroke-opacity=".55" stroke-width="4" '
        f'd="M0 {330 + i * 36}C220 {270 + i * 40} 420 {400 + i * 28} 700 {366 + i * 32}'
        f'S1130 {262 + i * 42} 1600 {330 + i * 34}V620H0Z"/>'
        for i, c in enumerate(greens))
    house = (
        '<g transform="translate(1110 372)"><path d="M-62 0L-46 -46H46L62 0Z" fill="#7A4A2C"/>'
        '<rect x="-44" y="0" width="88" height="34" fill="#B9793F"/>'
        '<rect x="-10" y="8" width="20" height="26" fill="#4A2D1E"/>'
        '<path d="M-40 34V56M-14 34V58M14 34V58M40 34V56" stroke="#4A2D1E" stroke-width="6"/></g>')
    return (
        '<defs><linearGradient id="a" x2="0" y2="1"><stop stop-color="#7CC0CE"/>'
        '<stop offset="1" stop-color="#EAF5E6"/></linearGradient></defs>'
        '<rect width="1600" height="600" fill="url(#a)"/>'
        '<circle cx="1240" cy="96" r="50" fill="#FFE08A"/>'
        '<path fill="#8DB9B4" d="M0 340L180 190L330 280L560 120L760 270L960 90L1180 250L1370 130L1600 290V420H0Z"/>'
        '<path fill="#4F8F84" d="M0 370L240 260L450 340L700 220L900 320L1130 190L1330 310L1600 220V460H0Z"/>'
        f'{_cloud(420, 210, 1.4, .85)}{_cloud(980, 226, 1.5, .85)}{_cloud(60, 90, 1)}{steps}{house}')


def _svg_phoco():
    """Phố cổ với đèn lồng."""
    houses = ""
    x = -20
    for i, (w, h) in enumerate(((190, 190), (150, 230), (210, 180), (170, 240), (190, 200),
                                (160, 250), (210, 190), (170, 235), (190, 205))):
        wall = ("#F0B63C", "#E6A02F", "#F5C65A")[i % 3]
        top = 470 - h
        doors = "".join(
            f'<rect x="{x + w * k:.0f}" y="394" width="{w * .2:.0f}" height="76" fill="#6A3B22"/>'
            f'<rect x="{x + w * k:.0f}" y="{top + 34}" width="{w * .2:.0f}" height="44" rx="3" fill="#2B6A63"/>'
            for k in (.12, .4, .68))
        houses += (
            f'<rect x="{x}" y="{top}" width="{w}" height="{h}" fill="{wall}"/>'
            f'<path d="M{x - 10} {top + 6}L{x + 16} {top - 44}H{x + w - 16}L{x + w + 10} {top + 6}Z" fill="#9C3F28"/>'
            f'<path d="M{x - 4} 382L{x + 10} 360H{x + w - 10}L{x + w + 4} 382Z" fill="#B24D30"/>{doors}')
        x += w
    lanterns = ""
    colors = ("#D8482C", "#F2B33D", "#E8683F", "#2F8F83", "#C93A56")
    for i in range(15):
        lx = 40 + i * 110
        ly = 74 + 34 * (1 - ((i % 5) - 2) ** 2 / 4)
        lanterns += (
            f'<g transform="translate({lx} {ly:.0f})"><path d="M0 -16V0" stroke="#3A2A3C" stroke-width="3"/>'
            f'<circle cy="26" r="46" fill="#FFD98A" opacity=".18"/>'
            f'<ellipse cy="26" rx="27" ry="25" fill="{colors[i % 5]}"/>'
            '<ellipse cy="26" rx="11" ry="25" fill="#fff" opacity=".22"/>'
            '<rect x="-10" y="-2" width="20" height="6" fill="#F7D774"/>'
            '<rect x="-10" y="48" width="20" height="6" fill="#F7D774"/>'
            f'<path d="M0 54V78" stroke="{colors[i % 5]}" stroke-width="5"/></g>')
    glow = "".join(
        f'<rect x="{(i * 211) % 1600}" y="{492 + (i * 31) % 98}" width="{50 + (i * 23) % 80}" height="5" '
        f'rx="2" fill="{colors[i % 2 + 1]}" opacity=".55"/>' for i in range(22))
    return (
        '<defs><linearGradient id="a" x2="0" y2="1"><stop stop-color="#2C4A6B"/>'
        '<stop offset=".55" stop-color="#B8697A"/><stop offset="1" stop-color="#F3A865"/></linearGradient></defs>'
        f'<rect width="1600" height="600" fill="url(#a)"/>{houses}'
        f'<rect y="470" width="1600" height="12" fill="#5A4A44"/><rect y="482" width="1600" height="118" fill="#23505A"/>{glow}'
        f'<path d="M-20 60Q275 104 535 60T1090 60T1640 60" fill="none" stroke="#3A2A3C" stroke-width="3"/>{lanterns}')


def _svg_bien():
    """Biển xanh, dừa và thuyền thúng."""
    boats = "".join(
        f'<g transform="translate({x} {y}) scale({s})"><path d="M-60 0C-56 44 56 44 60 0Z" fill="#8A5A2B"/>'
        '<ellipse rx="60" ry="14" fill="#5A3A20"/><ellipse rx="50" ry="9" fill="#C98F4E"/>'
        '<path d="M-10 -2L70 -60" stroke="#4A2D1E" stroke-width="6"/></g>'
        for x, y, s in ((1010, 420, 1), (1190, 380, .6)))
    return (
        '<defs><linearGradient id="a" x2="0" y2="1"><stop stop-color="#5EBBD0"/>'
        '<stop offset="1" stop-color="#E3F6EE"/></linearGradient>'
        '<linearGradient id="b" x2="0" y2="1"><stop stop-color="#1F8A93"/>'
        '<stop offset="1" stop-color="#7FD8C9"/></linearGradient></defs>'
        '<rect width="1600" height="600" fill="url(#a)"/>'
        '<circle cx="1050" cy="130" r="58" fill="#FFE08A"/>'
        f'{_cloud(640, 80, 1)}{_cloud(1220, 70, 1.2)}{_cloud(180, 110, 1.2)}'
        '<path fill="#5E9F92" d="M560 300C640 236 720 220 790 250C850 200 930 214 990 300Z"/>'
        '<path fill="#3B8073" d="M1180 300C1260 214 1370 206 1460 262C1510 250 1570 270 1600 300Z"/>'
        '<rect y="298" width="1600" height="302" fill="url(#b)"/>'
        '<path d="M0 340H240M420 356H640M860 336H1040M1280 350H1480M120 400H300M620 412H820" '
        'stroke="#fff" stroke-opacity=".4" stroke-width="4" stroke-linecap="round"/>'
        '<path fill="#fff" opacity=".8" d="M0 500C260 450 520 520 800 486S1300 440 1600 480V620H0Z"/>'
        '<path fill="#F4DDA6" d="M0 516C260 468 520 536 800 502S1300 458 1600 496V620H0Z"/>'
        f'{boats}{_palm(1330, 560, 1.35)}{_palm(1500, 590, 1.6, -1)}')


def _svg_songnuoc():
    """Miền Tây sông nước."""
    trees = "".join(_palm(x, 372, s, f) for x, s, f in (
        (80, .7, 1), (260, .9, -1), (560, .75, 1), (820, .65, -1), (1330, .95, 1), (1500, .8, -1)))
    bushes = "".join(
        f'<ellipse cx="{i * 105}" cy="372" rx="92" ry="{36 + (i * 17) % 30}" fill="{("#2F7F5B", "#3F9468")[i % 2]}"/>'
        for i in range(17))
    lotus = "".join(
        f'<g transform="translate({x} {y})"><ellipse rx="58" ry="14" fill="#2F7F5B"/>'
        '<path d="M0 -44C14 -28 14 -10 0 -2C-14 -10 -14 -28 0 -44Z" fill="#F7A8B8"/>'
        '<path d="M-32 -26C-10 -26 -2 -14 0 -2C-20 0 -32 -10 -32 -26ZM32 -26C10 -26 2 -14 0 -2C20 0 32 -10 32 -26Z" fill="#E77A95"/></g>'
        for x, y in ((720, 560), (930, 580), (1290, 556), (1480, 578), (240, 566)))
    fruit = "".join(
        f'<circle cx="{-96 + i * 24}" cy="{-22 - (i % 2) * 14}" r="17" fill="{("#F2B33D", "#E8683F", "#8DBF5A")[i % 3]}"/>'
        for i in range(8))
    boat = (
        '<g transform="translate(1090 470)">' + fruit +
        '<path d="M-190 -34C-120 -6 120 -6 200 -40C170 18 130 26 90 26H-90C-140 26 -170 8 -190 -34Z" fill="#6A3B22"/>'
        '<path d="M130 -24C126 -70 136 -92 148 -94C164 -92 170 -66 168 -30Z" fill="#7B3F61"/>'
        '<circle cx="149" cy="-104" r="13" fill="#E9B98E"/>'
        '<path d="M116 -106L149 -140L182 -106Z" fill="#F3DFA8"/>'
        '<path d="M160 -76L214 34" stroke="#4A2D1E" stroke-width="6"/></g>')
    return (
        '<defs><linearGradient id="a" x2="0" y2="1"><stop stop-color="#F7B267"/>'
        '<stop offset="1" stop-color="#FDEBC8"/></linearGradient>'
        '<linearGradient id="b" x2="0" y2="1"><stop stop-color="#D9B27A"/>'
        '<stop offset="1" stop-color="#7D9A6B"/></linearGradient></defs>'
        '<rect width="1600" height="600" fill="url(#a)"/><circle cx="1080" cy="180" r="74" fill="#FFF0BF"/>'
        f'{_cloud(620, 90, 1.1, .6)}{_cloud(1260, 80, 1, .6)}{trees}{bushes}'
        '<rect y="372" width="1600" height="228" fill="url(#b)"/>'
        '<path d="M60 420H320M480 440H700M1330 430H1540M420 510H600M820 530H1000" '
        f'stroke="#fff" stroke-opacity=".45" stroke-width="4" stroke-linecap="round"/>{boat}{lotus}')


def _scene_uri(body):
    svg = ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1600 600" '
           f'width="1600" height="600" preserveAspectRatio="xMidYMid slice">{body}</svg>')
    return "data:image/svg+xml;base64," + base64.b64encode(svg.encode("utf-8")).decode("ascii")


def _svg_monan():
    """Tô phở nóng, dùng cho món ăn chưa có ảnh."""
    steam = "".join(
        f'<path d="M{x} 210C{x - 34} 170 {x + 34} 130 {x} 84" fill="none" stroke="#fff" '
        'stroke-width="12" stroke-linecap="round" opacity=".55"/>' for x in (720, 800, 880))
    herbs = "".join(
        f'<ellipse cx="{x}" cy="{y}" rx="26" ry="11" fill="{c}" transform="rotate({a} {x} {y})"/>'
        for x, y, c, a in ((650, 268, "#4F9A4A", 20), (730, 252, "#B5523B", -12), (810, 270, "#B5523B", 10),
                           (890, 252, "#4F9A4A", -24), (950, 272, "#D8482C", 14)))
    return (
        '<rect width="1600" height="600" fill="#E9A23B"/>'
        '<rect y="452" width="1600" height="148" fill="#9C4A28"/>'
        '<ellipse cx="800" cy="478" rx="330" ry="30" fill="#7A3519"/>'
        f'{steam}<path d="M540 266C552 404 640 470 720 474H880C960 470 1048 404 1060 266Z" fill="#F7F3E8"/>'
        '<path d="M556 330C620 356 980 356 1044 330L1036 358C970 382 630 382 564 358Z" fill="#1F6F6B"/>'
        '<ellipse cx="800" cy="266" rx="260" ry="46" fill="#FFFDF5"/>'
        '<ellipse cx="800" cy="268" rx="232" ry="36" fill="#D98A35"/>'
        '<path d="M620 268C680 250 720 288 780 268S900 250 970 270" fill="none" stroke="#FFF3D2" stroke-width="9"/>'
        f'{herbs}<path d="M930 250L1190 96M960 262L1226 122" stroke="#5A2E1A" stroke-width="13" stroke-linecap="round"/>')

def _nen(top, bottom, ground="", ground_y=440):
    """Nền trời đổi màu và mặt đất cho các tranh theo loại địa điểm."""
    floor = f'<rect y="{ground_y}" width="1600" height="{600 - ground_y}" fill="{ground}"/>' if ground else ""
    return (
        f'<defs><linearGradient id="a" x2="0" y2="1"><stop stop-color="{top}"/>'
        f'<stop offset="1" stop-color="{bottom}"/></linearGradient></defs>'
        f'<rect width="1600" height="600" fill="url(#a)"/>{floor}')


def _cay(x, y, r, color="#2F7F5B"):
    return (
        f'<rect x="{x - r * .12:.0f}" y="{y - r}" width="{r * .24:.0f}" height="{r}" fill="#6B4A32"/>'
        f'<circle cx="{x}" cy="{y - r * 1.5:.0f}" r="{r}" fill="{color}"/>'
        f'<circle cx="{x - r * .7:.0f}" cy="{y - r * 1.1:.0f}" r="{r * .7:.0f}" fill="{color}"/>'
        f'<circle cx="{x + r * .7:.0f}" cy="{y - r * 1.1:.0f}" r="{r * .7:.0f}" fill="{color}"/>')


def _mai_cong(cx, y, w, h, color="#A8402A"):
    """Mái ngói đầu đao cong."""
    a = w / 2
    return (
        f'<path fill="{color}" d="M{cx - a - 34:.0f} {y - 22}Q{cx - a + 14:.0f} {y - 4} {cx - a * .62:.0f} {y - h}'
        f'H{cx + a * .62:.0f}Q{cx + a - 14:.0f} {y - 4} {cx + a + 34:.0f} {y - 22}L{cx + a - 6:.0f} {y + 10}H{cx - a + 6:.0f}Z"/>'
        f'<rect x="{cx - a * .62:.0f}" y="{y - h - 8}" width="{a * 1.24:.0f}" height="10" rx="4" fill="#F2B33D"/>')


def _svg_chua():
    """Chùa, đền, đình, miếu."""
    pillars = "".join(f'<rect x="{x}" y="330" width="18" height="110" fill="#8E2A1A"/>' for x in range(620, 981, 57))
    return (
        _nen("#F3B27A", "#FDEBCB", "#7FA861") + '<circle cx="1000" cy="150" r="60" fill="#FFF0BF"/>'
        + _cloud(420, 110, 1.1, .7) + _cloud(1080, 200, 1, .7)
        + '<path fill="#9DBE9A" d="M0 440Q260 250 520 400T1040 380T1600 330V440Z"/>'
        + _cay(470, 450, 62) + _cay(1140, 450, 70, "#3F9468")
        + '<rect x="600" y="330" width="400" height="110" fill="#F0C878"/>' + pillars
        + '<rect x="752" y="348" width="96" height="92" fill="#5A2E1A"/>'
        + _mai_cong(800, 330, 440, 78) + '<rect x="690" y="206" width="220" height="50" fill="#F0C878"/>'
        + _mai_cong(800, 208, 270, 66)
        + '<path fill="#D9CDB4" d="M580 440H1020L1050 470H550Z"/><path fill="#C4B697" d="M550 470H1050L1080 500H520Z"/>')


def _svg_thac():
    """Thác nước, suối."""
    streams = "".join(
        f'<path d="M{x} 130V{430 + i % 3 * 8}" stroke="#fff" stroke-opacity=".7" stroke-width="{5 + i % 3 * 4}"/>'
        for i, x in enumerate(range(706, 900, 24)))
    foam = "".join(f'<circle cx="{680 + i * 27}" cy="{446 + i % 2 * 12}" r="{24 + i % 3 * 7}" fill="#fff" opacity=".85"/>' for i in range(10))
    return (
        _nen("#9AD3D8", "#EAF6E4") + '<path fill="#6FA98C" d="M0 260Q400 60 800 120T1600 220V600H0Z"/>'
        '<path fill="#4C5F55" d="M380 130Q560 90 690 128V450H340Q420 300 380 130Z"/>'
        '<path fill="#3E5049" d="M910 128Q1060 90 1220 140Q1190 300 1270 450H910Z"/>'
        f'<rect x="690" y="122" width="220" height="330" fill="#A9E0E6"/>{streams}'
        '<rect y="446" width="1600" height="154" fill="#3BA3A6"/>'
        '<path d="M480 510H700M860 530H1100M620 566H900" stroke="#fff" stroke-opacity=".5" stroke-width="5" stroke-linecap="round"/>'
        + foam + _cay(420, 460, 74) + _cay(1190, 460, 84, "#3F9468") + _cay(300, 480, 90, "#256B4C") + _cay(1330, 480, 90, "#256B4C"))


def _svg_hang():
    """Hang động."""
    tops = "".join(
        f'<path fill="#4A3B4F" d="M{x} 0H{x + 70}L{x + 35} {90 + (i * 67) % 130}Z"/>' for i, x in enumerate(range(480, 1100, 62)))
    bottoms = "".join(
        f'<path fill="#6A5160" d="M{x} 600H{x + 80}L{x + 40} {500 - (i * 53) % 80}Z"/>' for i, x in enumerate((400, 500, 1010, 1110, 1200)))
    return (
        '<rect width="1600" height="600" fill="#2E2436"/><path fill="#F6C667" d="M560 470Q540 180 800 150T1040 470Z"/>'
        '<path fill="#FBE3B5" d="M640 470Q630 250 800 226T960 470Z"/>'
        '<path fill="#8FB8AE" d="M640 470Q720 380 790 420T960 440V470Z"/>'
        '<rect y="466" width="1600" height="134" fill="#2B6A73"/>'
        '<path d="M620 490H980M660 520H940M700 548H900" stroke="#F6C667" stroke-opacity=".7" stroke-width="7" stroke-linecap="round"/>'
        '<path d="M716 486H884Q860 516 800 516T716 486Z" fill="#5A3523"/><circle cx="800" cy="452" r="12" fill="#1D1722"/>'
        f'<path d="M784 488Q786 462 800 462T816 488Z" fill="#1D1722"/>{tops}{bottoms}')


def _svg_ho():
    """Hồ, đầm giữa núi."""
    return (
        _nen("#8CCBE0", "#F3F6E0") + _cloud(520, 90, 1.1) + _cloud(960, 130, 1)
        + '<path fill="#8DB9B4" d="M0 340L300 170L520 290L780 130L1010 290L1260 160L1600 320V360H0Z"/>'
        '<path fill="#4F8F84" d="M0 350Q300 250 560 330T1080 320T1600 300V370H0Z"/>'
        '<rect y="356" width="1600" height="244" fill="#4FA9B8"/>'
        '<path fill="#8DB9B4" opacity=".45" d="M520 356L780 500L1010 356Z"/>'
        '<path d="M440 420H640M900 440H1120M560 520H820M980 540H1160" stroke="#fff" stroke-opacity=".5" stroke-width="5" stroke-linecap="round"/>'
        '<path d="M690 456H910Q880 492 800 492T690 456Z" fill="#7A4A2C"/><circle cx="790" cy="410" r="13" fill="#E9B98E"/>'
        '<path d="M762 408L790 378L818 408Z" fill="#F3DFA8"/><path d="M770 458Q772 424 790 424T812 458Z" fill="#C8402A"/>'
        '<path d="M806 432L880 500" stroke="#4A2D1E" stroke-width="6"/>' + _cay(430, 600, 80) + _cay(1180, 610, 90, "#3F9468"))


def _svg_cho():
    """Chợ, phố mua sắm."""
    stalls = ""
    for i, x in enumerate((430, 690, 950)):
        color = ("#C8402A", "#1F6F6B", "#E8833A")[i]
        stripes = "".join(
            f'<path fill="{color if k % 2 == 0 else "#FFF6E3"}" d="M{x + k * 32} 210H{x + k * 32 + 32}V286A16 16 0 0 1 {x + k * 32} 286Z"/>'
            for k in range(7))
        goods = "".join(
            f'<circle cx="{x + 24 + k * 25}" cy="{396 - k % 2 * 14}" r="17" fill="{("#F2B33D", "#D8482C", "#8DBF5A", "#E77A95")[(k + i) % 4]}"/>'
            for k in range(8))
        stalls += (
            f'<path d="M{x + 10} 230V480M{x + 214} 230V480" stroke="#6B4A32" stroke-width="10"/>{stripes}{goods}'
            f'<rect x="{x - 4}" y="406" width="232" height="70" rx="6" fill="#B9793F"/>')
    return _nen("#F9D79B", "#FFF3DA", "#D9B78A", 466) + '<path fill="#EDC27E" d="M0 466V250H330V190H620V240H900V180H1240V250H1600V466Z"/>' + stalls


def _svg_nhatho():
    """Nhà thờ."""
    towers = "".join(
        f'<rect x="{x}" y="220" width="90" height="230" fill="#EBC9A8"/><path fill="#A8402A" d="M{x - 8} 222L{x + 45} 96L{x + 98} 222Z"/>'
        f'<path d="M{x + 45} 98V52M{x + 30} 68H{x + 60}" stroke="#5A3523" stroke-width="7"/>'
        f'<path fill="#5A3523" d="M{x + 28} 320V276A17 17 0 0 1 {x + 62} 276V320Z"/>' for x in (620, 890))
    return (
        _nen("#7FB9D6", "#FBEAD0", "#86AE6A", 446) + _cloud(470, 110, 1.1) + _cloud(1010, 170, .9)
        + f'<path fill="#F5DDBF" d="M700 450V250L800 170L900 250V450Z"/>{towers}'
        '<circle cx="800" cy="286" r="32" fill="#1F6F6B"/><circle cx="800" cy="286" r="32" fill="none" stroke="#A8402A" stroke-width="7"/>'
        '<path fill="#5A3523" d="M766 450V386A34 34 0 0 1 834 386V450Z"/>' + _cay(530, 456, 56) + _cay(1070, 456, 60, "#3F9468"))


def _svg_ditich():
    """Bảo tàng, dinh thự, khu di tích."""
    columns = "".join(f'<rect x="{x}" y="270" width="26" height="160" fill="#FFF6E3"/>' for x in range(592, 1000, 65))
    return (
        _nen("#94C7CF", "#FBEFD6", "#8FB573", 446) + _cloud(480, 100, 1) + _cloud(980, 80, 1.1)
        + '<rect x="560" y="260" width="480" height="180" fill="#E3B45E"/>' + columns
        + '<path fill="#C98F3F" d="M530 262L800 150L1070 262Z"/><path fill="#FFF6E3" d="M610 246L800 170L990 246Z"/>'
        '<rect x="764" y="330" width="72" height="110" fill="#5A3523"/><rect x="530" y="430" width="540" height="22" fill="#D9CDB4"/>'
        '<path d="M800 150V66" stroke="#5A3523" stroke-width="6"/><rect x="803" y="68" width="78" height="46" fill="#D32F1E"/>'
        '<path fill="#F7D13D" d="M842 76L847 87H858L849 94L852 105L842 98L832 105L835 94L826 87H837Z"/>'
        + _cay(480, 460, 58) + _cay(1130, 460, 62, "#3F9468"))


def _svg_vuichoi():
    """Khu vui chơi, công viên."""
    wheel = ""
    for i in range(10):
        dx, dy = ((1, 0), (.809, .588), (.309, .951), (-.309, .951), (-.809, .588),
                  (-1, 0), (-.809, -.588), (-.309, -.951), (.309, -.951), (.809, -.588))[i]
        cx, cy = 720 + dx * 170, 250 + dy * 170
        color = ("#C8402A", "#F2B33D", "#1F6F6B", "#E77A95", "#8DBF5A")[i % 5]
        wheel += (
            f'<path d="M720 250L{cx:.0f} {cy:.0f}" stroke="#fff" stroke-width="5"/>'
            f'<circle cx="{cx:.0f}" cy="{cy:.0f}" r="24" fill="{color}"/>')
    return (
        _nen("#6FB6D9", "#FCE7C6", "#7FB06A", 470) + _cloud(430, 80, .9) + _cloud(980, 100, 1.1)
        + '<path d="M720 250L620 480M720 250L820 480" stroke="#17504F" stroke-width="14"/>'
        f'<circle cx="720" cy="250" r="170" fill="none" stroke="#17504F" stroke-width="9"/>{wheel}<circle cx="720" cy="250" r="20" fill="#17504F"/>'
        '<path d="M900 476V360L1010 280L1120 360V476Z" fill="#FFF6E3"/><path fill="#C8402A" d="M880 366L1010 262L1140 366Z"/>'
        '<path fill="#F2B33D" d="M960 366L1010 262L1060 366Z"/><path fill="#5A3523" d="M980 476V410A30 30 0 0 1 1040 410V476Z"/>'
        + _cay(500, 486, 50) + _cay(1200, 486, 60, "#3F9468"))


def _svg_rung():
    """Rừng, vườn quốc gia."""
    back = "".join(f'<path fill="#6FA98C" d="M{x} 430L{x + 60} {180 + (i * 47) % 90}L{x + 120} 430Z"/>' for i, x in enumerate(range(-20, 1600, 84)))
    front = "".join(_cay(x, 520 + i % 2 * 24, 74 + (i * 13) % 34, ("#2F7F5B", "#3F9468", "#256B4C")[i % 3]) for i, x in enumerate(range(40, 1600, 170)))
    return (
        _nen("#A6D8CF", "#F4F4D2", "#5B9A4C", 420) + '<circle cx="860" cy="130" r="54" fill="#FFE9A8"/>' + back + front
        + '<path fill="#E3CC97" d="M760 600Q800 520 770 470T800 420H816Q800 470 850 520T880 600Z"/>')


def _svg_lang():
    """Bản làng, làng nghề."""
    houses = "".join(
        f'<g transform="translate({x} {y}) scale({s})"><rect x="-80" y="-70" width="160" height="80" fill="#C98F4E"/>'
        '<path fill="#8A5A2B" d="M-110 -60L-70 -150H70L110 -60Z"/><rect x="-18" y="-46" width="36" height="56" fill="#5A3523"/>'
        '<path d="M-70 10V46M-24 10V46M24 10V46M70 10V46" stroke="#5A3523" stroke-width="9"/></g>'
        for x, y, s in ((600, 380, .8), (980, 370, .85), (790, 440, 1.15)))
    fields = "".join(f'<path d="M0 {500 + i * 24}Q400 {480 + i * 24} 800 {504 + i * 24}T1600 {496 + i * 24}" stroke="#D9C04F" stroke-width="9" fill="none"/>' for i in range(5))
    return (
        _nen("#F6CF8E", "#FDF1D8", "#9CBF5C", 420) + _cloud(480, 100, 1, .8)
        + '<path fill="#7FA98F" d="M0 430L260 230L520 370L800 210L1090 360L1330 220L1600 380V430Z"/>'
        + _cay(480, 440, 60) + _cay(1120, 440, 64, "#3F9468") + houses + fields)


def _svg_lehoi():
    """Lễ hội, biểu diễn."""
    flags = "".join(
        f'<path fill="{("#C8402A", "#F2B33D", "#1F6F6B", "#E77A95")[i % 4]}" d="M{420 + i * 58} {92 + abs(6 - i) * -5 + 30}h44l-22 50z"/>' for i in range(14))
    people = "".join(
        f'<circle cx="{x}" cy="402" r="20" fill="#E9B98E"/><path fill="{c}" d="M{x - 40} 520Q{x - 34} 426 {x} 426T{x + 40} 520Z"/>'
        f'<path fill="#F3DFA8" d="M{x - 38} 398L{x} 358L{x + 38} 398Z"/>'
        for x, c in ((540, "#7B3F61"), (640, "#1F6F6B"), (960, "#C8402A"), (1060, "#3F8379")))
    return (
        _nen("#7A3B52", "#F0A35E", "#5A2E3A", 510) + f'<path d="M400 100Q800 160 1240 100" fill="none" stroke="#FFF3D2" stroke-width="4"/>{flags}{people}'
        '<ellipse cx="800" cy="330" rx="104" ry="104" fill="#A8402A"/><circle cx="800" cy="330" r="84" fill="#FBE3B5"/>'
        '<circle cx="800" cy="330" r="30" fill="#F2B33D"/><path d="M730 430L700 520M870 430L900 520" stroke="#4A2D1E" stroke-width="14"/>'
        '<path d="M880 250L970 190M720 250L630 190" stroke="#F3DFA8" stroke-width="10" stroke-linecap="round"/>')


def _svg_cau():
    """Cầu qua sông."""
    cables = "".join(f'<path d="M{t} 170L{t + d} 376" stroke="#FFF6E3" stroke-width="4"/>' for t in (610, 990) for d in range(-180, 181, 36))
    return (
        _nen("#F0A878", "#FDE6C4") + '<circle cx="800" cy="210" r="70" fill="#FFF0BF"/>'
        '<path fill="#8FB8AE" d="M0 400Q300 300 620 372T1200 350T1600 340V420H0Z"/><rect y="410" width="1600" height="190" fill="#3B8E97"/>'
        f'{cables}<path d="M610 150V470M990 150V470" stroke="#C8402A" stroke-width="24"/><rect y="372" width="1600" height="20" fill="#7A3519"/>'
        '<path d="M480 470H640M720 500H920M1000 480H1160M560 550H760" stroke="#fff" stroke-opacity=".5" stroke-width="5" stroke-linecap="round"/>')


def _svg_diaan():
    """Đĩa đồ ăn, dùng cho món nướng, món cuốn, bánh..."""
    leaves = "".join(
        f'<ellipse cx="{x}" cy="{y}" rx="52" ry="20" fill="{c}" transform="rotate({a} {x} {y})"/>'
        for x, y, c, a in ((600, 330, "#4F9A4A", -28), (640, 372, "#7DB255", 16), (1000, 340, "#4F9A4A", 30), (960, 384, "#7DB255", -14)))
    pieces = "".join(
        f'<rect x="{x}" y="{y}" width="112" height="46" rx="23" fill="{c}" transform="rotate({a} {x + 56} {y + 23})"/>'
        for x, y, c, a in ((668, 300, "#C9743A", -14), (780, 288, "#D98A35", 10), (700, 352, "#D98A35", 8), (818, 344, "#C9743A", -10)))
    return (
        '<rect width="1600" height="600" fill="#2F7F78"/><path fill="#286E68" d="M0 420H1600V600H0Z"/>'
        '<ellipse cx="800" cy="392" rx="330" ry="150" fill="#1D5651"/><ellipse cx="800" cy="350" rx="320" ry="150" fill="#FFFDF5"/>'
        f'<ellipse cx="800" cy="346" rx="250" ry="108" fill="#EFE6D2"/>{leaves}{pieces}'
        '<ellipse cx="1190" cy="200" rx="84" ry="42" fill="#FFFDF5"/><ellipse cx="1190" cy="196" rx="62" ry="28" fill="#B5523B"/>'
        '<circle cx="1174" cy="192" r="8" fill="#D8482C"/><circle cx="1204" cy="200" r="8" fill="#F2B33D"/>'
        '<path d="M400 160L560 470M436 150L588 458" stroke="#5A2E1A" stroke-width="13" stroke-linecap="round"/>')


def _svg_douong():
    """Rượu, cà phê, trà."""
    return (
        '<rect width="1600" height="600" fill="#C9805A"/><rect y="440" width="1600" height="160" fill="#6B3A26"/>'
        '<ellipse cx="800" cy="470" rx="300" ry="24" fill="#4F2A1B"/>'
        '<path d="M660 150H720V220Q790 260 790 330V430Q790 466 754 466H626Q590 466 590 430V330Q590 260 660 220Z" fill="#1F6F6B"/>'
        '<rect x="652" y="116" width="76" height="44" rx="8" fill="#F2B33D"/><rect x="590" y="320" width="200" height="84" fill="#FBE3B5"/>'
        '<circle cx="690" cy="362" r="26" fill="#C8402A"/><path d="M850 350H1010L992 452Q988 466 972 466H888Q872 466 868 452Z" fill="#F7F3E8"/>'
        '<ellipse cx="930" cy="352" rx="80" ry="18" fill="#FFFDF5"/><ellipse cx="930" cy="354" rx="66" ry="12" fill="#8A5A2B"/>'
        '<path d="M906 316Q886 280 906 250M954 316Q934 280 954 250" stroke="#fff" stroke-opacity=".55" stroke-width="10" fill="none" stroke-linecap="round"/>')


def _svg_traicay():
    """Trái cây, đặc sản vườn."""
    return (
        '<rect width="1600" height="600" fill="#F6D98A"/><rect y="450" width="1600" height="150" fill="#B9793F"/>'
        '<circle cx="690" cy="300" r="78" fill="#E8833A"/><circle cx="820" cy="262" r="86" fill="#8DBF5A"/><circle cx="930" cy="312" r="72" fill="#C8402A"/>'
        '<circle cx="760" cy="336" r="62" fill="#F2B33D"/><circle cx="866" cy="344" r="58" fill="#A4508B"/>'
        '<path d="M820 178Q826 146 856 134Q858 168 820 178Z" fill="#2F7F5B"/><path d="M690 224Q672 196 640 194Q650 226 690 224Z" fill="#2F7F5B"/>'
        '<path d="M570 346H1040L990 470Q984 486 966 486H644Q626 486 620 470Z" fill="#8A5A2B"/>'
        '<path d="M584 382H1026M600 420H1010M614 456H996" stroke="#C98F4E" stroke-width="10"/><rect x="556" y="334" width="498" height="24" rx="12" fill="#6B4A32"/>')


def _svg_nghiduong():
    """Khách sạn, khu nghỉ dưỡng có hồ bơi."""
    windows = "".join(
        f'<rect x="{x}" y="{y}" width="34" height="30" rx="4" fill="{("#1F6F6B", "#F2B33D")[(x + y) % 3 == 0]}"/>'
        for y in range(176, 380, 50) for x in range(690, 910, 58))
    umbrellas = "".join(
        f'<path d="M{x} 380V470" stroke="#6B4A32" stroke-width="7"/><path fill="{c}" d="M{x - 66} 398Q{x} 326 {x + 66} 398Z"/>'
        f'<path fill="#FFF6E3" d="M{x - 60} 470H{x + 50}L{x + 70} 440H{x + 84}L{x + 58} 486H{x - 60}Z"/>'
        for x, c in ((540, "#C8402A"), (1050, "#E8833A")))
    return (
        _nen("#7CC5DA", "#FCEBCB", "#EBD6A6", 420) + _cloud(430, 90, 1) + _cloud(1000, 110, 1.1)
        + '<rect x="660" y="146" width="280" height="290" rx="8" fill="#FFF6E3"/><rect x="644" y="132" width="312" height="22" rx="6" fill="#A8402A"/>'
        + windows + _palm(500, 440, .9) + _palm(1110, 440, .95, -1) + umbrellas
        + '<path fill="#3BB0BE" d="M560 500H1040Q1110 600 1060 600H540Q490 600 560 500Z"/>'
        '<path d="M620 530H760M840 550H980M660 576H800" stroke="#fff" stroke-opacity=".6" stroke-width="5" stroke-linecap="round"/>')


SCENES = {
    "monan": _svg_monan,
    "chua": _svg_chua, "thac": _svg_thac, "hang": _svg_hang, "ho": _svg_ho, "cho": _svg_cho,
    "nhatho": _svg_nhatho, "ditich": _svg_ditich, "vuichoi": _svg_vuichoi, "rung": _svg_rung,
    "lang": _svg_lang, "lehoi": _svg_lehoi, "cau": _svg_cau,
    "diaan": _svg_diaan, "douong": _svg_douong, "traicay": _svg_traicay,
    "nghiduong": _svg_nghiduong,
    "vinh": _svg_vinh, "nui": _svg_nui, "phoco": _svg_phoco,
    "bien": _svg_bien, "song": _svg_songnuoc,
}

# Tỉnh/thành nào dùng tranh nào
PROVINCE_SCENE = {
    "Hà Nội": "phoco", "Hải Phòng": "vinh", "Quảng Ninh": "vinh", "Ninh Bình": "vinh",
    "Bắc Ninh": "phoco", "Hưng Yên": "song", "Huế": "phoco", "Đà Nẵng": "bien",
    "Thanh Hóa": "bien", "Nghệ An": "bien", "Hà Tĩnh": "bien", "Quảng Trị": "vinh",
    "Quảng Ngãi": "bien", "Gia Lai": "bien", "Khánh Hòa": "bien",
    "Hồ Chí Minh": "phoco", "Cần Thơ": "song", "Đồng Nai": "nui", "Tây Ninh": "nui",
    "Vĩnh Long": "song", "Đồng Tháp": "song", "An Giang": "song", "Cà Mau": "song",
}
# Những nơi có cảnh khác với tỉnh của mình
PLACE_SCENE = {
    "Hội An": "phoco", "Phú Quốc": "bien", "Hà Tiên": "bien", "Vũng Tàu": "bien",
    "Côn Đảo": "bien", "Mũi Né": "bien", "Phan Thiết": "bien", "Pleiku": "nui",
    "Măng Đen": "nui", "Kon Tum": "nui", "Pù Luông": "nui", "Cô Tô": "bien",
    "Đồ Sơn": "bien", "Tuy Hòa": "bien", "Phú Yên": "bien", "Lăng Cô": "bien",
    "Yên Tử": "nui", "Nam Du": "bien", "Hòn Sơn": "bien", "Phú Quý": "bien",
    "Tà Đùng": "nui", "Bình Liêu": "nui",
}


def scene_for(destination):
    """Chọn tranh hợp với điểm đến; không nhận ra thì dùng tranh vịnh biển."""
    text = _norm(destination)
    for place, scene in PLACE_SCENE.items():
        if _norm(place) in text:
            return scene
    for prov, info in DESTINATIONS.items():
        if any(_norm(n) in text for n in [prov] + info.get("aka", [])):
            return PROVINCE_SCENE.get(prov, "nui")
    return "vinh"


# Từ khóa trong tên địa điểm -> tranh minh họa. Xét từ trên xuống, khớp cái nào trước dùng cái đó.
KIND_WORDS = [
    ("song", "chợ nổi|chèo xuồng"), ("ho", "biển hồ|chèo thuyền|kayak"), ("phoco", "đồng hồ"), ("bien", "vũng chùa|cửa hội|lăng cô"), ("nui", "đồi chè|đồi thông"), ("lang", "làng cổ|làng chài|bản làng"),
    ("lehoi", "lễ hội|festival|hội|làng chèo|múa rối|rối nước|hát|show|nghe|đờn ca|cồng chiêng|võ cổ truyền|tuồng|cải lương|ca huế|nhã nhạc"),
    ("nhatho", "nhà thờ|thánh địa la vang|tòa giám mục|đan viện"),
    ("cho", "chợ|vincom|phố đi bộ|phố đêm|đường sách|lotte|aeon"),
    ("chua", "chùa|đền|đình|miếu|phủ dầy|phủ tây hồ|thiền viện|tịnh xá|tòa thánh|tháp|lăng|phật|văn miếu|thánh đường|đàn nam giao|quán thánh"),
    ("thac", "thác|suối"),
    ("hang", "hang|động|thẩm ồm|ngũ động|hầm|địa đạo|thạch động"),
    ("vuichoi", "vinwonders|vinpearl|công viên|sun world|asia park|safari|khu vui chơi|happy land|máng trượt|zipline|water park|novaworld|grand world|mộc châu island|ecopark|flamingo|cáp treo"),
    ("cau", "cầu"),
    ("rung", "vườn quốc gia|rừng|khu bảo tồn|sân chim|vườn chim|hàng thông|trekking|xem thú|xem linh trưởng"),
    ("bien", "biển|bãi|đảo|hòn|cù lao xanh|vịnh|mũi|gành|ghềnh|rạn|lặn|hải đăng|lướt ván|eo gió|kỳ co|đồi cát|trượt cát|câu mực"),
    ("ho", "hồ|đầm|phá|kayak|đập|thủy điện"),
    ("ditich", "quảng trường|bảo tàng|dinh|di tích|nhà tù|nhà đày|nhà|thành|căn cứ|tượng đài|tượng|nghĩa trang|mộ|chiến khu|cột mốc|cột cờ|ngã ba|truông bồn|đại nội|biệt thự|ngục|bệnh xá|khu lưu niệm|chiến thắng"),
    ("song", "chèo|cồn|cù lao|sông|chợ nổi|kênh|du thuyền|vườn trái cây|đi thuyền|đi xuồng"),
    ("lang", "làng|bản|buôn|sóc|lò|cánh đồng|vườn"),
    ("nui", "núi|đèo|đỉnh|đồi|cao nguyên|thung lũng|săn mây|dốc|leo|ruộng bậc thang|dù lượn|cổng trời"),
    ("phoco", "phố"),
]
SPECIAL_KINDS = 6  # mấy dòng đầu là trường hợp đặc biệt, xét trước cả chữ đầu tiên

# Chữ đầu tiên đã nói rõ loại địa điểm thì theo chữ đó ("Hồ Thác Bà" là hồ, không phải thác)
FIRST_WORDS = {
    "hồ": "ho", "đầm": "ho", "thác": "thac", "suối": "thac", "biển": "bien", "bãi": "bien",
    "đảo": "bien", "hòn": "bien", "vịnh": "bien", "mũi": "bien", "chùa": "chua", "đền": "chua",
    "đình": "chua", "miếu": "chua", "tháp": "chua", "hang": "hang", "động": "hang",
    "đồi": "nui", "núi": "nui", "đỉnh": "nui", "đèo": "nui", "săn": "nui", "leo": "nui",
}


@st.cache_data
def scene_for_place(place, province):
    """Chọn tranh hợp với loại địa điểm; không rõ loại thì dùng tranh của tỉnh."""
    text = " " + re.sub(r"[^\w]+", " ", place.lower()) + " "
    for name in ("hội an", "hội quán", "hồ chí minh", "điện biên phủ"):
        text = text.replace(name, "")
    for scene, words in KIND_WORDS[:SPECIAL_KINDS]:
        if any(f" {w} " in text for w in words.split("|")):
            return scene
    first = FIRST_WORDS.get(text.split()[0] if text.split() else "")
    if first:
        return first
    for scene, words in KIND_WORDS[SPECIAL_KINDS:]:
        if any(f" {w} " in text for w in words.split("|")):
            return scene
    return scene_for(province)


FOOD_SCENES = (
    ("douong", "rượu cà trà sữa mật"),
    ("traicay", "bưởi cam hồng na nho mận táo vải nhãn xoài sầu dừa chuối dâu hạt quýt chôm dưa vú thanh mãng gạo"),
    ("monan", "bún phở cháo canh lẩu súp mì miến hủ"),
)


def scene_for_food(name):
    """Tranh cho món chưa có ảnh: tô, đĩa, đồ uống hay trái cây."""
    first = name.lower().split()[0]
    if name.lower().startswith(("cà đắng", "cà pháo")):
        return "diaan"
    for scene, words in FOOD_SCENES:
        if first in words.split():
            return scene
    return "diaan"


APP_CSS = """
<style>
@import url('https://fonts.googleapis.com/css2?family=Be+Vietnam+Pro:wght@400;500;600;700&family=Phudu:wght@600;700;800&display=swap');

:root {
    --bien-dam: #12383D; --bien: #1F6F6B; --suong: #F2F7F4; --vien: #D3E2DB;
    --den-long: #C8402A; --lua: #F2B33D; --chu: #17353A; --chu-phu: #4C676A;
    --tieu-de: 'Phudu', 'Be Vietnam Pro', 'Segoe UI', sans-serif;
}

/* ===== Nền và chữ chung ===== */
.stApp { background: var(--suong); color: var(--chu); }
.stApp, .stApp p, .stApp label, [data-testid="stMarkdownContainer"], .stApp input, .stApp textarea, .stApp button {
    font-family: 'Be Vietnam Pro', 'Segoe UI', sans-serif;
}
[data-testid="stHeader"] { background: transparent; }
.block-container { padding-top: 3.6rem; padding-bottom: 3rem; max-width: 1180px; }

/* ===== Menu bên trái ===== */
[data-testid="stSidebar"] { background: var(--bien-dam); border-right: 0; }
[data-testid="stSidebar"] * { color: #E4F0EB; }
.brand { font-family: var(--tieu-de); font-size: 30px; font-weight: 800; line-height: 1; color: #fff; }
.brand span { color: var(--lua) !important; }
.brand-sub { font-size: 13px; color: #A9C7C0 !important; margin: 8px 0 18px; }
[data-testid="stSidebar"] .stRadio, [data-testid="stSidebar"] .stRadio > div,
[data-testid="stSidebar"] [class*="st-key-nav_page"], [data-testid="stSidebar"] [role="radiogroup"] > * { width: 100% !important; }
[data-testid="stSidebar"] [role="radiogroup"] { gap: 6px; }
[data-testid="stSidebar"] [role="radiogroup"] label {
    width: 100%; margin: 0; padding: 11px 14px; border-radius: 10px; cursor: pointer;
}
[data-testid="stSidebar"] [role="radiogroup"] label div:not(:has(p)):not(p *):not(:has(input)) { display: none; }
[data-testid="stSidebar"] [role="radiogroup"] label p { font-size: 15px; font-weight: 500; }
[data-testid="stSidebar"] [role="radiogroup"] label:hover { background: rgba(255,255,255,.08); }
[data-testid="stSidebar"] [role="radiogroup"] label:has(input:checked) { background: var(--lua); }
[data-testid="stSidebar"] [role="radiogroup"] label:has(input:checked) p { color: var(--bien-dam); font-weight: 700; }

/* ===== Tranh bìa đầu trang ===== */
.hero {
    min-height: 250px; border-radius: 22px; overflow: hidden; margin-bottom: 20px;
    padding: 34px 40px; display: flex; flex-direction: column; justify-content: center;
    background-size: cover; background-position: 100% 60%;
}
.hero.big { min-height: 370px; }
.hero .t { font-family: var(--tieu-de); font-weight: 800; font-size: 44px; line-height: 1.12; color: #fff; max-width: 540px; text-wrap: balance; }
.hero.big .t { font-size: 62px; }
.hero .s { font-size: 16px; line-height: 1.6; color: #F1F7F4; max-width: 430px; margin-top: 12px; }

/* ===== Dải số liệu ===== */
.stats, .ticket, .tcard, .poster, .pcard, .cost { margin-bottom: 14px; }
.days-weather { display: grid; grid-template-columns: repeat(auto-fill, minmax(172px, 1fr)); gap: 12px; margin-bottom: 10px; }
.days-weather > div { background: #fff; border: 1px solid var(--vien); border-radius: 14px; padding: 14px 16px; font-size: 13px; line-height: 1.5; color: var(--chu-phu); }
.days-weather > div.usual { background: transparent; border-style: dashed; border-color: #A9C4BB; }
.days-weather b { display: block; font-size: 14px; color: var(--chu); }
.days-weather .sky { font-size: 30px; line-height: 1.3; margin-top: 6px; }
.days-weather .deg { font-size: 20px; font-weight: 700; color: var(--bien); }
.days-weather .warn { color: var(--den-long); font-weight: 600; }
.pack-head { display: flex; justify-content: space-between; gap: 12px; margin-bottom: 8px; font-size: 16px; color: var(--chu); }
.pack-head span { font-size: 14px; color: var(--chu-phu); }
[class*="st-key-pack_group"] { background: #fff; border-radius: 16px; }
.day-weather { font-size: 14px; color: var(--chu-phu); margin-bottom: 10px; }
.stats { display: flex; flex-wrap: wrap; background: #fff; border: 1px solid var(--vien); border-radius: 16px; }
.stats > div { flex: 1 1 150px; padding: 16px 22px; }
.stats > div + div { border-left: 1px dashed var(--vien); }
.stats .l { font-size: 13px; color: var(--chu-phu); }
.stats .v { font-size: 23px; font-weight: 700; color: var(--bien); margin-top: 3px; white-space: nowrap; }

.section-title {
    font-family: var(--tieu-de); font-weight: 700; font-size: 27px; line-height: 1.2;
    color: var(--bien-dam); margin: 26px 0 14px;
}

/* ===== Bưu ảnh điểm đến ===== */
.poster {
    height: 235px; border-radius: 16px; background-size: cover; background-position: 69% 50%;
    display: flex; align-items: flex-end; overflow: hidden;
}
.poster > div { width: 100%; padding: 46px 16px 13px; background: linear-gradient(transparent, rgba(10,38,42,.88)); }
.poster .n { font-family: var(--tieu-de); font-weight: 700; font-size: 25px; line-height: 1.1; color: #fff; }
.poster .d { font-size: 13px; color: #E4F0EB; margin-top: 3px; }

/* ===== Vé hành trình ===== */
.ticket { display: flex; background: #fff; border: 1px solid var(--vien); border-radius: 16px; overflow: hidden; }
.ticket .pic { flex: 0 0 26%; min-height: 150px; background-size: cover; background-position: 69% 50%; }
.ticket .info { flex: 1; min-width: 0; padding: 18px 22px; }
.ticket .stub { flex: 0 0 185px; padding: 18px 20px; border-left: 2px dashed var(--vien); }
.dest { font-family: var(--tieu-de); font-weight: 700; font-size: 27px; line-height: 1.15; color: var(--bien-dam); overflow-wrap: anywhere; }
.tname { font-size: 15px; color: var(--chu-phu); margin-top: 3px; overflow-wrap: anywhere; }
.kv { display: flex; flex-wrap: wrap; gap: 8px 26px; margin-top: 14px; }
.kv small, .stub small { display: block; font-size: 12px; color: var(--chu-phu); }
.kv b, .stub b { font-size: 15px; font-weight: 600; color: var(--chu); }
.stub b.money { font-size: 18px; color: var(--den-long); }
.tbadge { display: inline-block; padding: 4px 12px; border-radius: 99px; font-size: 12px; font-weight: 600; margin-bottom: 14px; }

.tcard { background: #fff; border: 1px solid var(--vien); border-radius: 18px; overflow: hidden; margin-top: 8px; }
.tcard .pic { height: 150px; background-size: cover; background-position: 69% 50%; padding: 14px; text-align: right; }
.tcard .body { padding: 16px 20px 18px; }
.tcard .cut { border-top: 2px dashed var(--vien); margin: 16px -20px 0; padding: 0 20px; }
.tbar { background: #E4EEE9; border-radius: 99px; height: 7px; overflow: hidden; margin-top: 16px; }
.tbar > div { height: 100%; border-radius: 99px; }
.tbar-label { color: var(--chu-phu); font-size: 13px; margin-top: 6px; }

/* ===== Khám phá ===== */
.phead {
    border-radius: 16px; min-height: 120px; padding: 20px 24px; margin: 26px 0 6px;
    display: flex; justify-content: space-between; align-items: flex-end; gap: 16px;
    background-size: cover; background-position: 100% 62%;
}
.phead .pn { font-family: var(--tieu-de); font-weight: 700; font-size: 32px; line-height: 1.1; color: #fff; }
.phead .pa { font-size: 13px; color: #E4F0EB; margin-top: 5px; max-width: 480px; }
.phead .rb { background: #fff; color: var(--bien-dam); padding: 6px 14px; border-radius: 99px; font-size: 13px; font-weight: 600; white-space: nowrap; }
.pcard {
    background: #fff; border: 1px solid var(--vien); border-radius: 14px; margin-top: 6px; overflow: hidden;
}
.pcard .row { padding: 13px 16px; display: flex; gap: 13px; align-items: flex-start; min-height: 190px; }
.photo { position: relative; height: 158px; background-size: cover; background-position: 50% 50%; overflow: hidden; }
.photo .of {
    position: absolute; top: 8px; left: 8px; max-width: calc(100% - 16px); padding: 3px 9px; border-radius: 99px;
    background: rgba(255, 255, 255, .92); color: #17353A; font-size: 11.5px; line-height: 1.45;
    white-space: nowrap; overflow: hidden; text-overflow: ellipsis;
}
.photo .real { position: absolute; inset: 0; background-size: cover; background-position: 50% 40%; }
.stApp .photo .by {
    position: absolute; right: 0; bottom: 0; max-width: 100%; padding: 3px 8px; font-size: 11px; line-height: 1.3;
    color: #fff; background: rgba(10,38,42,.72); border-top-left-radius: 8px; text-decoration: none;
    white-space: nowrap; overflow: hidden; text-overflow: ellipsis;
}
.big > .photo { height: 210px; border-radius: 12px; margin-bottom: 14px; }
.pemoji { width: 46px; height: 46px; border-radius: 50%; flex: 0 0 46px; display: flex; align-items: center; justify-content: center; font-size: 22px; }
.pname { font-weight: 600; font-size: 15px; line-height: 1.35; color: var(--chu); }
.pcat { font-size: 13px; font-weight: 500; margin-top: 2px; }

.pprice { font-size: 13px; line-height: 1.4; color: var(--chu-phu); margin-top: 2px; }
.paddr { font-size: 13px; line-height: 1.4; margin-top: 4px; }
.paddr a { color: var(--bien); text-decoration: none; }
.paddr a:hover { text-decoration: underline; }
.addr-tip { border: 1px solid #CFE0DC; border-radius: 12px; padding: 14px 18px; margin-bottom: 14px; font-size: 15px; }
.addr-tip .l, .addr-tip .n { font-size: 13px; color: var(--chu-phu); }
.addr-tip .v { margin: 4px 0; line-height: 1.45; }
.addr-tip a { color: var(--bien); font-weight: 600; white-space: nowrap; }
.price-tip { background: #FDF3DA; border-radius: 12px; padding: 14px 18px; margin-bottom: 14px; }
.price-tip .l, .price-tip .n { font-size: 13px; color: #6B4A08; }
.price-tip .v { font-size: 20px; font-weight: 700; color: var(--den-long); margin: 2px 0; }

.intro { padding: 4px 0 12px; }
.intro .n { font-family: var(--tieu-de); font-weight: 700; font-size: 24px; color: var(--chu); }
.intro .t { font-size: 16px; line-height: 1.45; margin-top: 4px; color: var(--chu); }
.intro .c { font-size: 13px; color: var(--chu-phu); margin: 6px 0 10px; }
.intro a.cc { display: inline; padding: 0; font-size: 13px; }
.intro a:not(.cc) { display: block; width: fit-content; padding: 5px 0; color: var(--bien); font-weight: 600; font-size: 14px; }

/* ===== Hộ chiếu ===== */
.stamp-page { background: #fff; border: 1px solid var(--vien); border-radius: 16px; padding: 18px; text-align: center; margin-bottom: 12px; }
.stamp-page img { width: 210px; max-width: 80%; }
.stamp-page img.dong { transform: rotate(-6deg); }
.stamp-page img.moi { animation: dong-dau .45s cubic-bezier(.2,.9,.3,1.2); }
@keyframes dong-dau { from { transform: rotate(8deg) scale(1.9); opacity: 0; } to { transform: rotate(-6deg) scale(1); opacity: 1; } }
@media (prefers-reduced-motion: reduce) { .stamp-page img.moi { animation: none; } }
.stamp-page .n { font-family: var(--tieu-de); font-weight: 700; font-size: 27px; color: var(--bien-dam); margin-top: 8px; }
.stamp-page .d { font-size: 14px; color: var(--chu-phu); }
.stamp-region { font-weight: 700; font-size: 16px; margin: 10px 0 8px; }
.stamps { display: grid; grid-template-columns: repeat(auto-fill, minmax(118px, 1fr)); gap: 14px; background: #fff; border: 1px solid var(--vien); border-radius: 16px; padding: 18px; margin-bottom: 14px; }
.stamps img { width: 100%; display: block; }
.stamps img.dong { transform: rotate(var(--xoay)); }
.stamps img.trong, .stamp-page img.trong { opacity: .45; }
.legend { display: flex; flex-wrap: wrap; gap: 6px 18px; font-size: 13px; color: var(--chu-phu); margin-bottom: 12px; }
.legend i { display: inline-block; width: 12px; height: 12px; border-radius: 3px; margin-right: 6px; vertical-align: -1px; }
[class*="st-key-memory_card"] { background: #fff; border-radius: 16px; }
.memory { display: flex; gap: 16px; align-items: flex-start; margin-bottom: 10px; }
.memory img { width: 84px; flex: 0 0 84px; transform: rotate(-6deg); }
.memory > div { min-width: 0; overflow-wrap: anywhere; }
.memory .n { font-weight: 700; font-size: 18px; color: var(--bien-dam); }
.memory .d { font-size: 13px; color: var(--chu-phu); margin: 2px 0 8px; }
.memory .t { font-size: 15px; line-height: 1.6; color: var(--chu); }

/* ===== Chi phí ===== */
.cost { display: grid; grid-template-columns: repeat(auto-fit, minmax(190px, 1fr)); gap: 12px; }
.cost > div { background: #fff; border: 1px solid var(--vien); border-radius: 14px; padding: 13px 16px; display: flex; gap: 12px; align-items: center; }
.cost small { display: block; font-size: 13px; color: var(--chu-phu); }
.cost b { font-size: 16px; font-weight: 600; color: var(--chu); }

/* ===== Lịch trình: đường đi nối các điểm dừng ===== */
.stop { display: flex; gap: 16px; position: relative; padding-bottom: 6px; }
.stop .when { flex: 0 0 54px; text-align: right; padding-top: 11px; font-weight: 700; font-size: 15px; color: var(--bien); }
.stop .when small { display: block; font-weight: 400; font-size: 12px; color: var(--chu-phu); }
.stop .pin { flex: 0 0 38px; height: 38px; margin-top: 4px; border-radius: 50%; display: flex; align-items: center; justify-content: center; font-size: 18px; z-index: 1; }
.stop::before { content: ""; position: absolute; left: 88px; top: 46px; bottom: -22px; border-left: 2px dotted #8FB8AE; }
.stop.last::before { display: none; }
.stop .what { flex: 1; min-width: 0; padding: 6px 0 12px; }
.activity-name { font-weight: 600; font-size: 17px; color: var(--chu); overflow-wrap: anywhere; }
.activity-info { font-size: 14px; color: var(--chu-phu); margin-top: 2px; }
.leg { font-size: 13px; color: var(--chu-phu); margin-top: 12px; }
.leg a { color: var(--bien); font-weight: 600; white-space: nowrap; }
.tix { display: grid; grid-template-columns: 1fr 1.3fr auto; gap: 4px 14px; align-items: center; padding: 10px 0; border-bottom: 1px solid var(--vien); }
.tix b { display: block; font-size: 15px; color: var(--chu); font-variant-numeric: tabular-nums; }
.tix small { display: block; font-size: 13px; color: var(--chu-phu); }
.tix .price { text-align: right; max-width: 150px; }
.tix .price b { color: var(--den-long); }
.leg .late { color: var(--den-long); font-weight: 600; margin-top: 2px; }
.activity-note { font-size: 14px; color: #6B4A08; background: #FDF3DA; padding: 8px 12px; border-radius: 8px; margin-top: 8px; overflow-wrap: anywhere; }

/* ===== Nút, ô nhập, khung ===== */
.stApp button[kind^="primary"], .stApp button[kind^="secondary"] {
    border-radius: 10px; min-height: 42px;
}
.stApp button[kind^="primary"] { background: var(--den-long); border-color: var(--den-long); }
.stApp button[kind^="primary"], .stApp button[kind^="primary"] p { color: #fff; font-weight: 600; }
.stApp button[kind^="primary"]:hover { background: #A93220; border-color: #A93220; }
.stApp button[kind^="secondary"] { background: #fff; border-color: #A9C7C0; }
.stApp button[kind^="secondary"], .stApp button[kind^="secondary"] p { color: var(--bien-dam); font-weight: 600; }
.stApp button[kind^="secondary"]:hover { background: #E3F0EB; border-color: var(--bien); }
.stApp button:disabled { opacity: .5; }
[data-testid="stWidgetLabel"] p { font-weight: 500; }
[data-testid="stForm"], [data-testid="stExpander"] details { background: #fff; border-color: var(--vien); border-radius: 16px; }
[data-testid="stExpander"] summary p { font-weight: 600; font-size: 16px; }
.foot { text-align: center; font-size: 13px; color: var(--chu-phu); padding-top: 34px; }

/* ===== Mỗi trang một màu: --p màu chính, --pd màu đậm, --bg màu nền ===== */
[class*="st-key-qa"] button { min-height: 84px !important; border-radius: 18px !important; }
[class*="st-key-qa"] button p { font-size: 18px !important; font-weight: 700 !important; }
.hero { position: relative; }
:root { --p:#D23B25; --pd:#8E1F10; --bg:#FFF6EE; }
.stApp { background: var(--bg); }
body:has(.pg-explore) { --p:#B45F00; --pd:#7A4300; --bg:#FFF8E6; }
body:has(.pg-trips) { --p:#2F8542; --pd:#17502A; --bg:#F1F9EE; }
body:has(.pg-schedule) { --p:#0E7FB3; --pd:#0A4A6B; --bg:#EDF8FD; }
body:has(.pg-packing) { --p:#0B8278; --pd:#07504A; --bg:#EAF8F5; }
body:has(.pg-passport) { --p:#8C3573; --pd:#561B46; --bg:#FBF1F8; }
body:has(.pg-account) { --p:#3D55B8; --pd:#243478; --bg:#F0F3FD; }
.block-container { max-width: 1240px; padding-top: 1.6rem; }
[data-testid="stSidebar"] { background: var(--p); } [data-testid="stSidebar"] * { color: #fff; }
.brand { font-size: 34px; } .brand span { color: #FFD25E !important; } .brand-sub { color: #fff !important; }
[data-testid="stSidebar"] [role="radiogroup"] label { border-radius: 14px; }
[data-testid="stSidebar"] [role="radiogroup"] label p { font-weight: 600; }
[data-testid="stSidebar"] [role="radiogroup"] label:has(input:checked) { background: #fff; }
[data-testid="stSidebar"] [role="radiogroup"] label:has(input:checked) p { color: var(--pd); }
.hero { min-height: 320px; padding: 0; border-radius: 32px; background: var(--p); flex-direction: row; justify-content: flex-start; align-items: stretch; }
.hero.big { min-height: 440px; }
.hero .art { position: absolute; inset: 0 0 0 38%; background-size: cover; background-position: 85% 60%; }
.hero .slab { position: relative; width: 54%; padding: 40px 90px 40px 44px; display: flex; flex-direction: column; justify-content: center; background: var(--p); border-radius: 0 50% 50% 0 / 0 100% 100% 0; box-shadow: 14px 0 0 #FFD25E; }
.hero .t { font-size: 58px; } .hero.big .t { font-size: 76px; } .hero .s { font-size: 17px; color: #fff; }
.stats { background: none; border: 0; gap: 14px; }
.stats > div { border: 0 !important; border-radius: 22px; padding: 20px 24px; background: #fff; }
.stats .v { font-size: 27px; color: inherit; } .stats .l { color: inherit; font-weight: 600; }
.stats > div:nth-child(1) { background: #FFD25E; color: #5A3A00; } .stats > div:nth-child(2) { background: #BFE8C6; color: #14502A; }
.stats > div:nth-child(3) { background: #BDE4F7; color: #0A4A6B; } .stats > div:nth-child(4) { background: #FFC9B8; color: #7C1F0E; } .stats > div:nth-child(5) { background: #E9CBE2; color: #561B46; }
.section-title { font-size: 36px; color: var(--pd); margin: 36px 0 16px; }
.poster { height: 330px; border-radius: 26px; } .poster .n { font-size: 32px; }
.ticket, .tcard, .pcard { border: 0; border-radius: 24px; }
.ticket .pic { flex-basis: 34%; min-height: 190px; } .ticket .info { padding: 26px 28px; } .ticket .stub { background: #FFD25E; border-left: 3px dashed #fff; padding: 26px 24px; }
.stApp .stub small, .stApp .stub b { color: #5A3A00; }
.dest { font-size: 36px; color: var(--pd); } .tcard .pic { height: 210px; }
.phead { border-radius: 26px; min-height: 170px; } .phead .pn { font-size: 46px; } .photo { height: 200px; }
.stApp button[kind^="primary"], .stApp button[kind^="secondary"] { border-radius: 14px; }
.stApp button[kind^="primary"] { background: var(--p); border-color: var(--p); }
.stApp button[kind^="secondary"] { border: 2px solid var(--p); } .stApp button[kind^="secondary"], .stApp button[kind^="secondary"] p { color: var(--pd); }
.st-key-qa2 button { background: #FFD25E !important; border-color: #FFD25E !important; } .st-key-qa3 button { background: #BDE4F7 !important; border-color: #BDE4F7 !important; }
[class*="st-key-pack_group"], [data-testid="stForm"], [data-testid="stExpander"] details { border: 0; border-radius: 22px; }
.stats .l { white-space: nowrap; }
[class*="st-key-qa"] button[kind^="secondary"] p { color: inherit; }
[data-testid="stSidebar"] [role="radiogroup"] label:hover { background: rgba(255,255,255,.16); }
.stApp [data-baseweb="select"] > div, .stApp [data-baseweb="select"] div, .stApp [data-testid="stTimeInput"] > div:not([data-testid="stWidgetLabel"]) div, .stApp [data-baseweb="input"], .stApp [data-baseweb="base-input"], .stApp [data-baseweb="textarea"], .stApp input, .stApp textarea { background-color: #fff; }
.stApp [data-testid="stNumberInputContainer"] button { background: #fff; }
.stApp [data-baseweb="select"] > div, .stApp [data-baseweb="input"], .stApp [data-baseweb="textarea"], .stApp [data-testid="stNumberInputContainer"] { border: 1px solid #C9CFC9; }
.stApp button[kind^="primary"]:hover { background: var(--pd); border-color: var(--pd); }
.stApp button[kind^="secondary"]:hover { background: var(--bg); border-color: var(--pd); }
.stats:has(> :nth-child(5)) > div { padding: 18px; flex-basis: 120px; } .stats:has(> :nth-child(5)) .v { font-size: 20px; }
.st-key-qa2 button { color: #5A3A00 !important; } .st-key-qa3 button { color: #0A4A6B !important; }

@media (max-width: 760px) {
    .hero, .hero.big { min-height: 0; flex-direction: column; border-radius: 24px; }
    .hero .art { position: static; height: 170px; background-position: 80% 60%; }
    .hero .slab { width: auto; padding: 24px 22px 26px; border-radius: 0; box-shadow: 0 -8px 0 #FFD25E; }
    .hero .t, .hero.big .t { font-size: 38px; }
    .stats { gap: 10px; }
    .stats > div { flex: 1 1 130px; padding: 14px; }
    .stats .v, .stats:has(> :nth-child(5)) .v { font-size: 18px; white-space: normal; }
    .section-title { font-size: 29px; }
    [class*="st-key-qa"] button { min-height: 58px !important; }
    .ticket { flex-direction: column; }
    .ticket .pic { flex: 0 0 110px; min-height: 110px; }
    .ticket .stub { flex: auto; border-left: 0; border-top: 3px dashed #fff; }
    .phead { flex-direction: column; align-items: flex-start; }
    .stats > div + div { border-left: 0; }
}
</style>
"""


# ==================== HÌNH TRANG TRÍ NHỎ ====================
# Vẽ kiểu nhãn dán vali, khung 100 x 100
ICONS = {
    "vali": '<path d="M37 27v-9q0-5 5-5h16q5 0 5 5v9" fill="none" stroke="#6B3A1E" stroke-width="6"/><rect x="13" y="27" width="74" height="54" rx="9" fill="#D9793A"/><path d="M27 27h9v54h-9zM64 27h9v54h-9z" fill="#8A4A24"/><rect x="25" y="46" width="13" height="10" rx="2" fill="#FFD25E"/><rect x="62" y="46" width="13" height="10" rx="2" fill="#FFD25E"/><circle cx="50" cy="60" r="9" fill="#BDE4F7"/><path d="M50 53l2 5 5 .5-4 3.500 1.500 5-4.500-3-4.500 3 1.500-5-4-3.500 5-.5z" fill="#D23B25"/><path d="M22 81h10v6H22zM68 81h10v6H68z" fill="#3A2418"/>',
    "mayanh": '<path d="M34 28l6-11h20l6 11z" fill="#2B4A50"/><rect x="10" y="27" width="80" height="54" rx="10" fill="#2B4A50"/><path d="M10 43h80v22H10z" fill="#D9793A"/><circle cx="50" cy="54" r="22" fill="#F4F1E6"/><circle cx="50" cy="54" r="16" fill="#17353A"/><circle cx="50" cy="54" r="10" fill="#3F9FB8"/><circle cx="45" cy="49" r="4" fill="#fff"/><rect x="72" y="32" width="11" height="7" rx="2" fill="#FFD25E"/><rect x="17" y="21" width="13" height="7" rx="2" fill="#D23B25"/>',
    "laban": '<circle cx="50" cy="54" r="37" fill="#E0A02F"/><circle cx="50" cy="54" r="29" fill="#FFF8E6"/><circle cx="50" cy="13" r="7" fill="none" stroke="#E0A02F" stroke-width="5"/><path d="M50 29v6M50 73v6M25 54h6M69 54h6" stroke="#6B4A08" stroke-width="3"/><path d="M65 37L56 59 44 49z" fill="#D23B25"/><path d="M35 71l9-22 12 10z" fill="#1F6F6B"/><circle cx="50" cy="54" r="4" fill="#fff"/>',
    "denlong": '<path d="M50 6v14M50 78v9" stroke="#6B3A1E" stroke-width="4"/><ellipse cx="50" cy="48" rx="35" ry="28" fill="#D23B25"/><ellipse cx="50" cy="48" rx="21" ry="28" fill="#E9573D"/><ellipse cx="50" cy="48" rx="8" ry="28" fill="#F58A5E"/><rect x="36" y="17" width="28" height="7" rx="3" fill="#FFD25E"/><rect x="36" y="72" width="28" height="7" rx="3" fill="#FFD25E"/><path d="M44 84h12l-2 13h-8z" fill="#E0A02F"/>',
    "nonla": '<path d="M30 58q-8 26 8 34M70 58q8 26-8 34" fill="none" stroke="#D23B25" stroke-width="4"/><path d="M50 14L92 62q-42 17-84 0z" fill="#F1D390"/><path d="M50 14L31 67M50 14v55M50 14l19 53" stroke="#CDA254" stroke-width="2.500"/><path d="M27 41q23 8 46 0M17 52q33 12 66 0" fill="none" stroke="#CDA254" stroke-width="2.500"/>',
    "maybay": '<g transform="rotate(38 50 50)"><path d="M50 5q8 7 8 22v11l34 21v10L58 60v18l11 9v7l-19-5-19 5v-7l11-9V60L8 69V59l34-21V27q0-15 8-22z" fill="#F7FBFC"/><path d="M50 5q8 7 8 22v3H42v-3q0-15 8-22z" fill="#3F9FB8"/><path d="M92 59v10l-14-4.500V50.500zM8 59v10l14-4.500V50.500z" fill="#D23B25"/><path d="M50 72v17" stroke="#D23B25" stroke-width="5"/></g>',
    "balo": '<path d="M36 22q0-13 14-13t14 13" fill="none" stroke="#17504A" stroke-width="6"/><rect x="10" y="48" width="14" height="32" rx="6" fill="#17504A"/><rect x="76" y="48" width="14" height="32" rx="6" fill="#17504A"/><rect x="20" y="19" width="60" height="70" rx="18" fill="#2FA08F"/><path d="M20 46h60v7H20z" fill="#17504A"/><rect x="29" y="58" width="42" height="25" rx="6" fill="#FFD25E"/><path d="M29 67h42" stroke="#B07A10" stroke-width="3"/><rect x="45" y="42" width="10" height="16" rx="3" fill="#D23B25"/>',
    "ve": '<g transform="rotate(-10 50 50)"><path d="M6 30h88v13a7 7 0 0 0 0 14v13H6V57a7 7 0 0 0 0-14z" fill="#FFD25E"/><path d="M68 31v38" stroke="#fff" stroke-width="3" stroke-dasharray="4 4"/><path d="M15 39h34M15 47h24" stroke="#8E5A00" stroke-width="4"/><path d="M15 61q18-9 40-6" fill="none" stroke="#D23B25" stroke-width="3" stroke-dasharray="4 3"/><circle cx="57" cy="55" r="4" fill="#D23B25"/><path d="M76 41h10M76 50h10M76 59h10" stroke="#8E5A00" stroke-width="4"/></g>',
    "hochieu": '<g transform="rotate(8 50 50)"><rect x="20" y="9" width="60" height="82" rx="7" fill="#1E6E4E"/><path d="M27 9h4v82h-4z" fill="#14503A"/><circle cx="54" cy="42" r="18" fill="none" stroke="#FFD25E" stroke-width="3.500"/><path d="M54 29l3.500 9 9.500.5-7.500 6 2.500 9-8-5-8 5 2.500-9-7.500-6 9.500-.5z" fill="#FFD25E"/><path d="M40 71h28M45 79h18" stroke="#FFD25E" stroke-width="4"/></g>',
    "bando": '<path d="M8 24l28-10 28 10 28-10v62L64 86 36 76 8 86z" fill="#CFE8C4"/><path d="M36 14l28 10v62L36 76z" fill="#A9D6B4"/><path d="M8 66q20-12 30 0t26 2 28-10v18L64 86 36 76 8 86z" fill="#7CC4DC"/><path d="M20 56q12-20 26-12t20 2" fill="none" stroke="#D23B25" stroke-width="3.500" stroke-dasharray="6 5"/><path d="M70 18q14 0 14 13 0 9-14 23-14-14-14-23 0-13 14-13z" fill="#D23B25"/><circle cx="70" cy="31" r="5" fill="#fff"/>',
    "dua": '<path d="M12 86q38-20 76 0z" fill="#F2CF86"/><path d="M50 78q-4-24 6-45" fill="none" stroke="#7A4A28" stroke-width="7"/><path d="M56 33Q38 12 18 27q20-2 38 6zM56 33Q30 27 23 50q13-14 33-17zM56 33Q62 8 86 18q-18 2-30 15zM56 33q26-4 32 19-13-15-32-19zM56 33q-6-19-22-25 21-2 22 25z" fill="#2F8542"/><circle cx="52" cy="38" r="4.500" fill="#8A4A24"/><circle cx="61" cy="39" r="4.500" fill="#8A4A24"/>',
    "thuyen": '<path d="M48 12q30 18 30 48H48z" fill="#D23B25"/><path d="M44 22Q20 38 18 60h26z" fill="#E9573D"/><path d="M52 30q14 8 20 20M52 44q12 4 17 12M40 36q-10 7-15 18" fill="none" stroke="#8E1F10" stroke-width="2.500"/><path d="M46 8v58" stroke="#6B3A1E" stroke-width="4"/><path d="M10 65h80q-7 18-20 18H30Q17 83 10 65z" fill="#8A4A24"/><path d="M4 88q12-8 23 0t23 0 23 0 23 0" fill="none" stroke="#3F9FB8" stroke-width="5"/>',
    "tien": '<rect x="8" y="34" width="70" height="40" rx="5" fill="#2F8542"/><rect x="16" y="24" width="70" height="40" rx="5" fill="#7CCB8B"/><circle cx="51" cy="44" r="11" fill="#E9F8EA"/><path d="M24 32h6M72 56h6" stroke="#2F8542" stroke-width="4"/><circle cx="76" cy="73" r="15" fill="#FFD25E"/><circle cx="76" cy="73" r="9" fill="none" stroke="#B07A10" stroke-width="3"/>',
    "nguoi": '<circle cx="33" cy="42" r="12" fill="#F2C39A"/><circle cx="68" cy="42" r="12" fill="#F2C39A"/><path d="M10 86q0-30 23-30t23 30z" fill="#D23B25"/><path d="M45 86q0-30 23-30t23 30z" fill="#1F6F6B"/><path d="M33 18L54 38q-21 7-42 0z" fill="#F1D390"/><path d="M55 39q1-15 13-15t13 15z" fill="#0E7FB3"/><path d="M52 39h22" stroke="#0A4A6B" stroke-width="4"/>',
    "lich": '<rect x="13" y="18" width="74" height="68" rx="9" fill="#fff"/><path d="M13 40V27q0-9 9-9h56q9 0 9 9v13z" fill="#D23B25"/><path d="M32 10v16M68 10v16" stroke="#17353A" stroke-width="6"/><path d="M24 50h10v9H24zM45 50h10v9H45zM66 50h10v9H66zM24 67h10v9H24z" fill="#BDE4F7"/><path d="M47 71l7 7 16-15" fill="none" stroke="#2F8542" stroke-width="6"/>',
    "nang": '<circle cx="40" cy="40" r="17" fill="#FFC23D"/><path d="M40 9v9M40 62v9M9 40h9M62 40h9M18 18l6 6M62 18l-6 6M18 62l6-6" stroke="#FFC23D" stroke-width="5"/><path d="M36 80a14 14 0 0 1 3-27 19 19 0 0 1 36 2 13 13 0 0 1 3 25z" fill="#EAF5FA"/><path d="M36 80a14 14 0 0 1-9-6q30 4 58-3a13 13 0 0 1-7 9z" fill="#BDD9E6"/>',
}
# Tên mục hoặc ô số liệu -> hình; mục nào không có ở đây thì không có hình
ICON_FOR = {
    "Chuyến đi gần đây": "vali", "Gợi ý điểm đến": "thuyen", "Tạo chuyến đi mới": "maybay",
    "Chuyến đi đã lưu": "ve", "Vé từ chỗ bạn đến nơi chơi": "maybay", "Gợi ý sẵn lịch trình": "laban", "Lịch gợi ý": "laban",
    "Thời tiết những ngày đi": "nang", "Quản lý chi phí chuyến đi": "tien", "Xuất lịch trình": "ve",
    "Thêm hoạt động mới": "dua", "Bản đồ chuyến đi": "bando", "Lịch trình chi tiết": "lich",
    "Thêm món của bạn": "nonla", "Danh sách đồ": "vali", "Video kỷ niệm": "mayanh",
    "Chuyến đã đi, chưa đóng dấu": "ve", "Sổ con dấu": "hochieu", "Kỷ niệm": "mayanh", "Sao lưu": "vali",
    "Chuyến đi": "vali", "Hoạt động đã lên lịch": "lich", "Thành viên": "nguoi", "Tổng ngân sách": "tien",
    "Tỉnh/thành": "bando", "Địa điểm": "thuyen", "Kết quả phù hợp": "laban", "Sắp tới": "maybay",
    "Số ngày": "nang", "Hoạt động": "dua", "Ngày đã lên lịch": "lich", "Đã xếp": "balo", "Nhiệt độ": "nang",
    "Đã đi được": "bando", "Danh hiệu": "nonla",
}
# Nhãn dán trên tranh bìa của từng trang: (hình to, hai hình nhỏ)
HERO_STICKERS = {
    "home": ("vali", "nonla", "maybay"), "explore": ("mayanh", "denlong", "laban"), "trips": ("ve", "vali", "maybay"),
    "schedule": ("bando", "lich", "dua"), "packing": ("balo", "nonla", "mayanh"),
    "passport": ("hochieu", "maybay", "laban"), "account": ("nonla", "thuyen", "ve"),
}


def _svg_uri(svg):
    return "data:image/svg+xml;base64," + base64.b64encode(svg.encode("utf-8")).decode("ascii")


def _icon_uri(name, sticker=False):
    """sticker=True thì có viền trắng quanh hình như nhãn dán."""
    body = ICONS[name]
    if sticker:
        body = ('<defs><filter id="v" x="-20%" y="-20%" width="140%" height="140%"><feMorphology in="SourceAlpha" operator="dilate" radius="4.5"/>'
                '<feGaussianBlur stdDeviation=".7"/><feComponentTransfer><feFuncA type="linear" slope="4"/></feComponentTransfer>'
                '<feColorMatrix values="0 0 0 0 1 0 0 0 0 1 0 0 0 0 1 0 0 0 1 0"/><feMerge><feMergeNode/><feMergeNode in="SourceGraphic"/></feMerge></filter></defs>'
                f'<g filter="url(#v)">{body}</g>')
    return _svg_uri(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="-8 -8 116 116" width="232" height="232">{body}</svg>')


@st.cache_data
def icon_css():
    route = _svg_uri('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 520 300" width="520" height="300"><path d="M10 285C90 150 190 300 270 200S330 40 500 40" fill="none" stroke="#fff" stroke-opacity=".5" stroke-width="4" stroke-dasharray="2 13" stroke-linecap="round"/><circle cx="12" cy="284" r="8" fill="#FFD25E"/></svg>')
    luggage = _svg_uri('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 300 250" width="300" height="250">'
                       '<path d="M20 70q60-60 130-20t120-30" fill="none" stroke="#fff" stroke-opacity=".6" stroke-width="3" stroke-dasharray="2 10" stroke-linecap="round"/>'
                       '<path d="M0 232q75-26 150-10t150-8v36H0z" fill="#fff" fill-opacity=".16"/>'
                       + "".join(f'<g transform="translate({x} {y}) scale({k})">{ICONS[i]}</g>' for i, x, y, k in
                                 (("maybay", 238, -4, .5), ("vali", 88, 106, 1.32), ("nonla", 108, 50, .9), ("dua", 6, 118, 1.2), ("mayanh", 212, 160, .74)))
                       + "</svg>")
    # Họa tiết mờ hai bên trang
    tile = _svg_uri('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 420 420" width="420" height="420"><g fill="none" stroke="#17353A" stroke-opacity=".055" stroke-width="3" stroke-linecap="round">'
                    '<path d="M20 120q70-90 150-30t130-40" stroke-dasharray="2 11"/><path d="M312 34l30 8-24 20-1-14z" stroke-linejoin="round"/>'
                    '<circle cx="80" cy="270" r="30"/><path d="M92 256l-8 20-16 8 8-20z"/><path d="M80 232v8M80 300v8M42 270h8M110 270h8"/>'
                    '<path d="M240 330l28-52 28 52zM276 330l22-38 26 38z" stroke-linejoin="round"/><path d="M200 350q12-10 24 0t24 0 24 0 24 0 24 0"/>'
                    '<path d="M330 180q18 0 18 17 0 12-18 30-18-18-18-30 0-17 18-17z"/><circle cx="330" cy="197" r="6"/></g></svg>')
    return ("<style>" + "".join(f".hinh-{n}{{background-image:url('{_icon_uri(n)}')}}.dan-{n}{{background-image:url('{_icon_uri(n, True)}')}}" for n in ICONS)
            + f".hero .slab{{background-image:url('{route}');background-repeat:no-repeat;background-position:calc(100% - 4px) 12px;background-size:190px}}"
            + f"[data-testid=\"stSidebar\"]{{background-image:url('{luggage}');background-repeat:no-repeat;background-position:50% calc(100% - 10px);background-size:88%}}"
            + f".stApp{{background-image:url('{tile}')}}"
            + ICON_RULES + "</style>")


ICON_RULES = """
.hinh, .dan { background-size: contain; background-repeat: no-repeat; background-position: 50% 50%; }
.dan { position: absolute; z-index: 2; filter: drop-shadow(0 4px 6px rgba(0,0,0,.28)); }
.dan.a { width: 122px; height: 122px; left: 47.500%; bottom: 16px; transform: rotate(-9deg); }
.dan.b { width: 74px; height: 74px; right: 26px; bottom: 20px; transform: rotate(10deg); }
.dan.c { width: 70px; height: 70px; left: 49.500%; top: 20px; transform: rotate(8deg); }
.big .dan.a { width: 158px; height: 158px; } .big .dan.b { width: 96px; height: 96px; } .big .dan.c { width: 88px; height: 88px; }
.section-title { display: flex; align-items: center; gap: 12px; }
.section-title .hinh { width: 54px; height: 54px; flex: 0 0 54px; filter: drop-shadow(0 2px 4px rgba(0,0,0,.25)); }
.stats > div { position: relative; }
.stats .hinh { position: absolute; right: 10px; top: 8px; width: 40px; height: 40px; }
.stats:has(> :nth-child(5)) .hinh { display: none; }
@media (max-height: 760px) { [data-testid="stSidebar"] { background-image: none !important; } }
@media (max-width: 760px) {
    .dan.a, .big .dan.a { width: 84px; height: 84px; left: auto; right: 14px; bottom: auto; top: 100px; }
    .dan.b, .big .dan.b { width: 50px; height: 50px; right: auto; left: 16px; bottom: auto; top: 104px; }
    .dan.c, .big .dan.c { width: 46px; height: 46px; left: 16px; top: 16px; }
    .section-title .hinh { width: 44px; height: 44px; flex-basis: 44px; }
    .stats .hinh { display: none; }
    .hero .slab { background-image: none !important; }
}
"""


def show_html(markup):
    """Hiển thị HTML; gộp thành một dòng để Markdown không hiểu nhầm là code."""
    st.markdown(" ".join(line.strip() for line in markup.splitlines()),
                unsafe_allow_html=True)


def hero(scene, title, text, big=False, page="home"):
    """Tranh bìa đầu trang. page chọn màu của cả trang, xem các dòng .pg-... trong APP_CSS."""
    stickers = "".join(f'<div class="dan {spot} dan-{name}"></div>' for spot, name in zip("abc", HERO_STICKERS[page]))
    show_html(f"""
    <div class="hero pg-{page}{' big' if big else ''}">
        <div class="art" style="background-image:url('{_scene_uri(SCENES[scene]())}')"></div>
        <div class="slab">
            <div class="t">{title}</div>
            <div class="s">{text}</div>
        </div>
        {stickers}
    </div>
    """)


def small_icon(label, kind="hinh"):
    return f'<span class="hinh {kind}-{ICON_FOR[label]}"></span>' if label in ICON_FOR else ""


def stats_strip(stats):
    show_html('<div class="stats">' + "".join(
        f'<div><div class="l">{label}</div><div class="v">{value}</div>{small_icon(label)}</div>'
        for label, value in stats) + "</div>")


def section_title(text):
    show_html(f'<div class="section-title">{small_icon(text, "dan")}<span>{text}</span></div>')


@st.cache_data
def scene_css():
    """Mỗi tranh một class, để không phải lặp lại tranh trong từng thẻ."""
    return "<style>" + "".join(
        f".tranh-{key}{{background-image:url('{_scene_uri(draw())}')}}"
        for key, draw in SCENES.items()) + "</style>"


# Ảnh thật lấy từ Wikimedia Commons, lưu trong tệp này:
# {"tên địa điểm" (hoặc "tên|tỉnh" khi trùng tên): {"img": link ảnh, "page": trang gốc, "by": tác giả và giấy phép}}
# Có thêm "of" nghĩa là mượn ảnh của nơi/món cùng loại, trên thẻ sẽ ghi rõ "Ảnh minh họa"
PHOTO_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "hinh_anh.json")


@st.cache_data
def _read_photos(modified):
    try:
        with open(PHOTO_FILE, "r", encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return {}


def photo_html(place, province, category):
    """Ảnh của địa điểm; chưa có ảnh hoặc mất mạng thì hiện tranh minh họa."""
    modified = os.path.getmtime(PHOTO_FILE) if os.path.exists(PHOTO_FILE) else 0
    photos = _read_photos(modified)
    photo = photos.get(f"{place}|{province}") or photos.get(place)
    if category == "food":
        scene = scene_for_food(place)
    elif category == "resorts":
        scene = "nghiduong"
    else:
        scene = scene_for_place(place, province)
    label = html.escape(place, quote=True)
    if not photo:
        return f'<div class="photo tranh-{scene}" role="img" aria-label="Tranh minh họa {label}"></div>'
    img, page, by = (html.escape(photo[k], quote=True) for k in ("img", "page", "by"))
    tag = f'<span class="of">Ảnh minh họa: {html.escape(photo["of"])}</span>' if photo.get("of") else ""
    return (
        f'<div class="photo tranh-{scene}"><div class="real" role="img" aria-label="{label}" '
        f'style="background-image:url(&quot;{img}&quot;)"></div>{tag}'
        f'<a class="by" href="{page}" target="_blank">Ảnh: {by}</a></div>')


def scene_style(destination, shade=""):
    uri = _scene_uri(SCENES[scene_for(destination)]())
    return f"background-image:{shade + ',' if shade else ''}url('{uri}')"


# ==================== PAGE 1: HOME ====================

def go_to_trips():
    st.session_state.nav_page = "📋 Chuyến đi của tôi"


def go_to_explore():
    city = st.session_state.get("home_city", "")
    st.session_state.explore_search = city
    st.session_state.nav_page = "🔍 Khám phá địa điểm"


def go_to_schedule(trip_id=None):
    if trip_id:
        st.session_state.schedule_trip_select = trip_id
    st.session_state.nav_page = "📅 Lập lịch trình"


def go_to_packing(trip_id):
    st.session_state.packing_trip_select = trip_id
    st.session_state.nav_page = "🎒 Đồ mang đi"


def explore_place(name):
    st.session_state.explore_search = name
    st.session_state.nav_page = "🔍 Khám phá địa điểm"


# Bưu ảnh gợi ý trên trang chủ: (tên, mô tả)
HOME_POSTERS = [
    ("Hạ Long", "Du thuyền giữa núi đá vôi"),
    ("Sa Pa", "Ruộng bậc thang và biển mây"),
    ("Hội An", "Phố cổ mùa đèn lồng"),
    ("Phú Quốc", "Biển xanh và hàng dừa"),
]



# ==================== TẢI APP VỀ MÁY ====================
# Hai tệp này nằm cạnh sd.py; thiếu tệp nào thì phần đó tự ẩn
ANDROID_FILE = "TravelPlanner.apk"
ICON_FILE = "bieu_tuong.png"
# Safari cần biểu tượng ở một địa chỉ web riêng, nên lấy từ GitHub
ICON_LINK = "https://raw.githubusercontent.com/tuan240207-maker/travel-plannerr/main/" + ICON_FILE

# Chạy ở trang ngoài cùng: đổi tên và biểu tượng "Streamlit" thành của Travel Planner khi cài trang thành app,
# và giữ lại lời mời cài của trình duyệt cho nút "Cài vào máy tính"
APP_NAME_SCRIPT = """
(() => {
  if (window.travelPlannerApp) return;
  window.travelPlannerApp = {invite: null, installed: false};
  addEventListener("beforeinstallprompt", e => { e.preventDefault(); travelPlannerApp.invite = e; });
  addEventListener("appinstalled", () => { travelPlannerApp.invite = null; travelPlannerApp.installed = true; });
  const root = location.origin, icon = "ICON_DATA";
  const about = {
    id: root + "/travel-planner", name: "Travel Planner", short_name: "Travel Planner", lang: "vi",
    start_url: root + "/?embed=true", scope: root + "/", display: "standalone",
    background_color: "#F2F7F4", theme_color: "#F2F7F4",
    icons: ["any", "maskable"].map(purpose => ({src: icon, sizes: "512x512", type: "image/png", purpose}))
  };
  const put = (tag, key, name, field, value) => {
    document.head.querySelectorAll(`${tag}[${key}="${name}"]`).forEach(old => old.remove());
    const made = document.createElement(tag);
    made.setAttribute(key, name); made.setAttribute(field, value); document.head.append(made);
  };
  put("link", "rel", "apple-touch-icon", "href", "ICON_LINK");
  put("meta", "name", "apple-mobile-web-app-title", "content", "Travel Planner");
  put("meta", "name", "theme-color", "content", "#F2F7F4");
  put("link", "rel", "manifest", "href", "data:application/manifest+json," + encodeURIComponent(JSON.stringify(about)));
})();
"""

INSTALL_BUTTON = """<!DOCTYPE html><html lang="vi"><meta charset="utf-8"><style>
body { margin: 0; font-family: "Source Sans Pro", "Source Sans", sans-serif; color: #4C6468; }
button { width: 100%; height: 42px; border: 0; border-radius: 10px; background: #C8402A; color: #fff;
  font: inherit; font-size: 16px; font-weight: 600; cursor: pointer; }
button:hover, button:focus-visible { background: #A93421; } button[hidden] { display: none; }
p { margin: 0; font-size: 14px; line-height: 1.4; }</style>
<button id="go" hidden>⬇️ Cài vào máy tính</button><p id="note" role="status">Đang kiểm tra trình duyệt…</p><script>
const go = document.getElementById("go"), note = document.getElementById("note"), start = Date.now();
const app = () => { try { return window.top.travelPlannerApp || {}; } catch (e) { return {}; } };
const show = () => {
  go.hidden = !app().invite;
  note.textContent = app().installed ? "Đã cài xong. Bạn tìm Travel Planner trong menu Start nhé." : app().invite ? ""
    : Date.now() - start < 5000 ? "Đang kiểm tra trình duyệt…" : "Bạn cài theo các bước ngay dưới đây nhé.";
};
setInterval(show, 500); show();
go.onclick = async () => { const invite = app().invite; if (!invite) return;
  window.top.travelPlannerApp.invite = null; await invite.prompt(); show(); };
</script></html>"""


def run_page(page, height):
    if hasattr(st, "iframe"):
        st.iframe(page, height=height)
    else:
        import streamlit.components.v1 as components
        components.html(page, height=height)


def name_the_app():
    icon = app_file(ICON_FILE)
    if not icon:
        return
    script = APP_NAME_SCRIPT.replace("ICON_DATA", "data:image/png;base64," + base64.b64encode(icon).decode())
    script = json.dumps(script.replace("ICON_LINK", ICON_LINK)).replace("</", "<\\/")
    run_page("<script>try { const d = window.top.document, s = d.createElement('script'); "
             f"s.textContent = {script}; d.head.append(s); s.remove(); }} catch (e) {{}}</script>", 1)


@st.cache_data
def _app_file(path, modified):
    with open(path, "rb") as f:
        return f.read()


def app_file(name):
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), name)
    try:
        return _app_file(path, os.path.getmtime(path))
    except OSError:
        return None


def inside_app():
    """Đang mở bằng app đã cài thì không cần mời tải app nữa."""
    try:
        return bool(getattr(st.context, "is_embedded", False)) or \
            "TravelPlannerApp" in (st.context.headers.get("User-Agent") or "")
    except Exception:
        return False


def download_app_box():
    if inside_app():
        return
    android = app_file(ANDROID_FILE)
    with st.expander("📲 Tải app về điện thoại hoặc máy tính"):
        c1, c2, c3 = st.columns(3)
        with c1:
            st.markdown("**Điện thoại Android**")
            if android:
                st.download_button("⬇️ Tải cho Android", android, file_name=ANDROID_FILE,
                                   mime="application/vnd.android.package-archive", key="get_android",
                                   type="primary", use_container_width=True)
            st.caption("Tải xong bấm vào tệp, chọn Cài đặt. Nếu máy hỏi, "
                       "bạn cho phép trình duyệt cài ứng dụng rồi quay lại cài tiếp.")
        with c2:
            st.markdown("**Máy tính Windows**")
            run_page(INSTALL_BUTTON, 44)
            st.caption("Hoặc mở trang này bằng Edge, bấm dấu ba chấm ở góc trên, chọn Công cụ khác (More tools), "
                       "Ứng dụng (Apps), rồi Cài trang web này dưới dạng ứng dụng (Install this site as an app).")
        with c3:
            st.markdown("**iPhone, iPad**")
            st.caption("Mở trang này bằng Safari, bấm nút Chia sẻ, chọn Thêm vào MH chính. "
                       "Biểu tượng sẽ nằm cạnh các app khác.")


def page_home(data):
    trips = sorted(
        data.get("trips", []),
        key=lambda t: t.get("created_at", ""),
        reverse=True
    )

    # ==================== HERO ====================
    hero("vinh", "Hôm nay mình đi đâu?",
         "Tìm điểm đến, xếp lịch từng ngày và giữ ngân sách "
         "cho chuyến đi của bạn.", big=True)

    # ==================== STATISTICS ====================
    total_trips = len(trips)

    total_places = sum(
        len(day_activities)
        for trip in trips
        for day_activities in trip.get("schedule", {}).values()
    )

    total_budget = sum(
        trip.get("budget", 0)
        for trip in trips
    )

    total_members = sum(
        trip.get("members", 1)
        for trip in trips
    )

    stats_strip([
        ("Chuyến đi", total_trips),
        ("Hoạt động đã lên lịch", total_places),
        ("Thành viên", total_members),
        ("Tổng ngân sách", f"{total_budget:,.0f} đ"),
    ])

    # ==================== QUICK ACTIONS ====================
    c1, c2, c3 = st.columns(3)

    with c1:
        st.button(
            "➕ Tạo chuyến đi mới",
            key="qa1",
            use_container_width=True,
            type="primary",
            on_click=go_to_trips
        )

    with c2:
        st.button(
            "🔍 Khám phá địa điểm",
            key="qa2",
            use_container_width=True,
            on_click=go_to_explore
        )

    with c3:
        st.button(
            "📅 Lập lịch trình",
            key="qa3",
            use_container_width=True,
            on_click=go_to_schedule
        )

    download_app_box()

    # ==================== RECENT TRIPS ====================
    section_title("Chuyến đi gần đây")

    if trips:
        for trip in trips[:3]:
            show_html(trip_ticket_html(trip))
            st.button(
                "📅 Xem lịch trình",
                key=f"home_schedule_{trip['id']}",
                on_click=go_to_schedule, args=(trip["id"],)
            )
    else:
        st.info("Bạn chưa có chuyến đi nào. Hãy tạo chuyến đi đầu tiên!")

    # ==================== EXPLORE DESTINATIONS ====================
    section_title("Gợi ý điểm đến")

    for col, (name, desc) in zip(st.columns(4), HOME_POSTERS):
        with col:
            show_html(f"""
            <div class="poster" style="{scene_style(name)}">
                <div><div class="n">{name}</div><div class="d">{desc}</div></div>
            </div>
            """)
            st.button(f"Khám phá {name}", key=f"poster_{name}",
                      use_container_width=True,
                      on_click=explore_place, args=(name,))

    cities = list(DESTINATIONS.keys())

    st.selectbox(
        "📍 Hoặc chọn tỉnh/thành khác",
        cities,
        key="home_city"
    )

    st.button(
        "🔎 Khám phá tỉnh/thành này",
        use_container_width=True,
        type="primary",
        on_click=go_to_explore
    )

    # ==================== FOOTER ====================
    show_html('<div class="foot">Travel Planner. Chúc bạn có một chuyến đi vui!</div>')


# ==================== PAGE 2: EXPLORE ====================
EXPLORE_CATS = {
    "attractions": ("🏛️", "Tham quan", "#DDEFEA", "#1F6F6B"),
    "food": ("🍜", "Ăn uống", "#FBE3DC", "#B23621"),
    "entertainment": ("🎢", "Vui chơi", "#FDF0CF", "#8A5B00"),
    "resorts": ("🏨", "Nghỉ dưỡng", "#E3E9F3", "#34507A"),
}
EXPLORE_CAT_FILTER = {
    "Tất cả": None,
    "🏛️ Tham quan": "attractions",
    "🍜 Ăn uống": "food",
    "🎢 Vui chơi": "entertainment",
    "🏨 Nghỉ dưỡng": "resorts",
}
EXPLORE_REGION_FILTER = ["Tất cả", "Miền Bắc", "Miền Trung & Tây Nguyên", "Miền Nam"]
EXPLORE_PER_PAGE = 4  # số tỉnh/thành mỗi trang
EXPLORE_PREVIEW = 12  # số địa điểm hiện sẵn cho mỗi tỉnh/thành


def preview_items(items):
    """Chọn vài địa điểm hiện trước, chia đều cho các loại đang có."""
    cats = list(dict.fromkeys(cat for cat, _ in items))
    quota = EXPLORE_PREVIEW // len(cats)
    out = []
    for cat in cats:
        out += [it for it in items if it[0] == cat][:quota]
    return out


def expand_province(prov):
    st.session_state.setdefault("explore_open", set()).add(prov)


def _norm(text):
    """Bỏ dấu + chữ thường, để gõ 'da lat' vẫn ra 'Đà Lạt'."""
    text = unicodedata.normalize("NFD", text.lower().replace("đ", "d"))
    return "".join(c for c in text if unicodedata.category(c) != "Mn")


def explore_search_results(query, cat_key, region):
    """Trả về {tỉnh: [(cat, place), ...]} theo thứ tự trong DESTINATIONS."""
    q = _norm(query.strip())
    cats = [cat_key] if cat_key else list(EXPLORE_CATS.keys())
    out = {}
    for prov, info in DESTINATIONS.items():
        if region != "Tất cả" and info.get("region") != region:
            continue
        prov_hit = bool(q) and (
            q in _norm(prov) or any(q in _norm(a) for a in info.get("aka", []))
        )
        items = []
        for cat in cats:
            for place in info.get(cat, []):
                if not q or prov_hit or q in _norm(place):
                    items.append((cat, place))
        if items:
            out[prov] = items
    return out



# ==================== VIDEO GIỚI THIỆU TỈNH THÀNH ====================
# Video ngắn (dưới 4 phút) trên YouTube, phát bằng trình phát của YouTube nên không tốn chỗ lưu.
# Mỗi dòng: (vùng, mã video, số giây, tên video, kênh, các địa danh cũng dẫn tới video này)
# Muốn đổi video: thay mã video, tức phần sau "watch?v=" trong địa chỉ YouTube.
PROVINCE_VIDEOS = {
    "Hà Nội": [
        ("Hà Nội", "MT8vPndyDa8", 214, "Toàn cảnh Hà Nội", "Hachi8Media", ""),
    ],
    "Hải Phòng": [
        ("Hải Phòng", "B66ngP5mwrs", 110, "Hai Phong – The Red Flamboyant City", "Grand Journey Lâm Vũ", ""),
        ("Hải Dương", "ufb7GTMAb2I", 140, "Di tích Côn Sơn - Kiếp Bạc, Hải Dương", "Đào Tiến Triển", ""),
    ],
    "Tuyên Quang": [
        ("Tuyên Quang", "rGfppfIB5Gg", 121, "Tuyên Quang, nơi vẻ đẹp hội tụ", "Du lịch Tuyên Quang", ""),
        ("Hà Giang", "k02boAaurJI", 153, "Hà Giang mùa xuân - Có một Hà Giang đẹp như mơ", "HA GIANG TRE TRAVEL", "Đồng Văn, Mã Pí Lèng, Hoàng Su Phì, Mèo Vạc, Quản Bạ"),
    ],
    "Lào Cai": [
        ("Lào Cai", "2_86KFKD1wE", 191, "Sapa, Vietnam By Drone", "Welcome To Vietnam", ""),
        ("Yên Bái", "weSAe5Zz5H8", 79, "Mù Cang Chải mùa lúa chín", "Kameraman Detour", "Mù Cang Chải, Nghĩa Lộ, Tú Lệ"),
    ],
    "Thái Nguyên": [
        ("Thái Nguyên", "YcuYz8hz_Ko", 114, "Mùa du lịch Thái Nguyên 2026: Hồ trên núi - Trà trong mây", "Báo và Phát thanh Truyền hình Thái Nguyên", ""),
        ("Bắc Kạn", "ib2x104-JTQ", 63, "This is Ba Be Lake", "HOÀNG ĐÔNG BẮC TV", "Ba Bể"),
    ],
    "Phú Thọ": [
        ("Phú Thọ", "4G-OrlI-cts", 201, "Đền Hùng - Tìm về Đất Tổ linh thiêng", "Đất Tổ", ""),
        ("Vĩnh Phúc", "GAeBmeYnOIQ", 140, "Tam Đảo, thị trấn sương mù", "Flycam 4K", "Tam Đảo"),
        ("Hòa Bình", "rWCICt3FfYA", 159, "Thung lũng Mai Châu - Hòa Bình", "Phan Vu Production", "Mai Châu, Kim Bôi"),
    ],
    "Bắc Ninh": [
        ("Bắc Ninh", "UlUHN2mdsL4", 238, "Bắc Ninh trong tôi", "Nếm TV", ""),
        ("Bắc Giang", "Zp1M9dN2lFg", 164, "Thành phố Bắc Giang", "Amazing Things in Vietnam", "Tây Yên Tử, Lục Ngạn"),
    ],
    "Quảng Ninh": [
        ("Quảng Ninh", "iTkYCuq1GJU", 185, "Quảng Ninh - Tinh hoa di sản, thăng hoa cảm xúc", "Heritage Vietnam Airlines", ""),
    ],
    "Ninh Bình": [
        ("Ninh Bình", "aoUIUiNWY88", 185, "Trang An, Ninh Binh - The world natural and cultural heritage", "Amazing Things in Vietnam", ""),
        ("Hà Nam", "3QRGSGW21Jg", 177, "Chùa Tam Chúc", "Flycam 4K", "Tam Chúc"),
        ("Nam Định", "3MBcumap-Kc", 164, "Thành phố Nam Định, vẻ đẹp tiềm ẩn", "GREAT NAM ĐỊNH", ""),
    ],
    "Hưng Yên": [
        ("Hưng Yên", "5DgOPyLi-bk", 196, "Về Hưng Yên ghé thăm Phố Hiến", "Hoàng Khuyên", ""),
        ("Thái Bình", "QrASY8fbXBk", 126, "Vẻ đẹp biển Cồn Vành nhìn từ trên cao", "Ký Ức Thái Bình", "Đồng Châu, Cồn Vành, Thái Thụy"),
    ],
    "Cao Bằng": [
        ("Cao Bằng", "9hhu0Jspays", 178, "Non nước Cao Bằng - Thác Bản Giốc", "Hachi8Media", ""),
    ],
    "Lạng Sơn": [
        ("Lạng Sơn", "1INf94xtCPc", 188, "Bắc Sơn, thiên đường màu xanh lá cây", "Flycam 4K", ""),
    ],
    "Điện Biên": [
        ("Điện Biên", "P5vU3orx9b0", 52, "Vinh quang Điện Biên Phủ - Trải nghiệm bất tận", "Đài Truyền hình Điện Biên", ""),
    ],
    "Lai Châu": [
        ("Lai Châu", "CcCxJIKOc40", 107, "Lai Châu - Vùng đất thiên nhiên kỳ vĩ", "Thông tin Chính phủ", ""),
    ],
    "Sơn La": [
        ("Sơn La", "Dp6wG9Soncw", 180, "Vẻ đẹp khó cưỡng của cao nguyên Mộc Châu", "Vietnam Road Trip", ""),
    ],
    "Thanh Hóa": [
        ("Thanh Hóa", "VKdf0T2mzcs", 127, "Sắc màu văn hóa xứ Thanh", "TRUYỀN HÌNH VIỆT TRAVEL", ""),
    ],
    "Nghệ An": [
        ("Nghệ An", "WNvaEIJDNQ0", 214, "Tổng hợp các địa danh của Nghệ An", "Nếm TV", ""),
    ],
    "Hà Tĩnh": [
        ("Hà Tĩnh", "LKTGGFxfDrY", 129, "7 địa điểm không thể bỏ qua khi đến Hà Tĩnh", "Black Moon", ""),
    ],
    "Quảng Trị": [
        ("Quảng Trị", "od1RqQ8N4PI", 180, "Quang Tri Flycam 2023", "SMedia", ""),
        ("Quảng Bình", "VeP5nxrLXc0", 70, "Quảng Bình đến để yêu", "VTV24", "Phong Nha, Đồng Hới, Kẻ Bàng, Sơn Đoòng, Tân Hóa"),
    ],
    "Huế": [
        ("Huế", "H9jnHww5fEs", 207, "Cố đô Huế - Vùng đất di sản", "Vuover", ""),
    ],
    "Đà Nẵng": [
        ("Đà Nẵng", "l2KxczkJdn8", 211, "Đà Nẵng nhìn từ trên cao", "nd.vietcuong", ""),
        ("Quảng Nam", "9nYDcx31DlU", 136, "Phố cổ Hội An", "Dân Xê Dịch", "Hội An, Mỹ Sơn, Cù Lao Chàm, Tam Kỳ"),
    ],
    "Quảng Ngãi": [
        ("Quảng Ngãi", "DgHY-zbQN2A", 177, "Quảng Ngãi - Những cảnh bay từ trên cao tuyệt đẹp", "Amedio Media", ""),
        ("Kon Tum", "GarFh9yaRLw", 72, "Du lịch Kon Tum: trải nghiệm văn hóa, khám phá thiên nhiên", "Tây Nguyên Ơi", "Măng Đen, Ngọc Hồi"),
    ],
    "Gia Lai": [
        ("Gia Lai", "xN2fHYQmDRU", 51, "Chào mừng bạn đến Gia Lai", "Tây Nguyên Ơi", ""),
        ("Bình Định", "G9wnPh4jSE4", 134, "Cảnh đẹp Quy Nhơn, Bình Định", "QUY NHON HOMES", "Quy Nhơn, Nhơn Lý, Tây Sơn"),
    ],
    "Khánh Hòa": [
        ("Khánh Hòa", "Qe4nyY7Rieg", 162, "This is Khanh Hoa", "Phạm Hưng", ""),
        ("Ninh Thuận", "Msiu1GdsoVM", 179, "Ninh Thuận - Miền đất tiên cảnh", "Việt Lê", "Phan Rang, Vĩnh Hy, Ninh Chữ"),
    ],
    "Lâm Đồng": [
        ("Lâm Đồng", "MILNjcJETQQ", 146, "Dalat, Vietnam by Drone", "Welcome To Vietnam", ""),
        ("Bình Thuận", "XMWxvKWst3o", 184, "Mui Ne, Phan Thiet by Drone", "Welcome To Vietnam", "Phan Thiết, Mũi Né, Phú Quý"),
        ("Đắk Nông", "hVOXbTbuchs", 113, "Tà Đùng - Đắk Nông", "SônMedia", "Gia Nghĩa, Tà Đùng"),
    ],
    "Đắk Lắk": [
        ("Đắk Lắk", "F71F5lD4UAw", 233, "Du lịch Đắk Lắk - Hành trình đến với thiên nhiên", "DU LỊCH ĐẮK LẮK", ""),
        ("Phú Yên", "5t5beAI-OcI", 182, "Phú Yên from above", "Kop Dinh", "Tuy Hòa, Sông Cầu, Gành Đá Đĩa"),
    ],
    "Hồ Chí Minh": [
        ("Hồ Chí Minh", "YgVqB43x1xI", 187, "100 điều thú vị: Du lịch Thành phố Hồ Chí Minh", "Vibrant Ho Chi Minh City", ""),
        ("Bình Dương", "M9FC7Q2FwEo", 122, "Thành phố mới Bình Dương", "Color Trip", "Thủ Dầu Một"),
        ("Bà Rịa - Vũng Tàu", "j2wN3W0ZsDg", 146, "Thành phố Vũng Tàu", "M&Q Channel", "Vũng Tàu, Hồ Tràm, Long Hải"),
        ("Côn Đảo", "HXbU15DQvo8", 205, "Côn Đảo - Hòn đảo linh thiêng nhất Việt Nam", "Travel Flycam", ""),
    ],
    "Cần Thơ": [
        ("Cần Thơ", "T8eG0diHCmA", 211, "Khám phá Cần Thơ", "Hachi8Media", ""),
        ("Sóc Trăng", "G7WtZDhAik4", 59, "Sóc Trăng - Huyền thoại xứ Bạc", "Hà Viễn Du", "Vĩnh Châu"),
        ("Hậu Giang", "wwiXZt-yLxU", 158, "Thành phố Vị Thanh, Hậu Giang", "VIVU TV", "Vị Thanh, Ngã Bảy"),
    ],
    "Đồng Nai": [
        ("Đồng Nai", "Ii0AozxlMu8", 98, "Cảnh sắc thiên nhiên của Vườn quốc gia Cát Tiên", "VTV SHOWS", ""),
        ("Bình Phước", "dhZaAIy1-7E", 88, "Binh Phuoc Province", "IMax Wedding", "Bà Rá, Đồng Xoài, Bù Gia Mập"),
    ],
    "Tây Ninh": [
        ("Tây Ninh", "SIKblzAO-Hs", 135, "Toàn cảnh núi Bà Đen nhìn từ trên cao", "OneTouch Media", ""),
        ("Long An", "nWeNjhdHVP4", 134, "Khám phá Làng nổi Tân Lập - Long An", "Kênh của Đại TG", "Đồng Tháp Mười, Tân An"),
    ],
    "Vĩnh Long": [
        ("Vĩnh Long", "DDFuV7toeGA", 101, "Vĩnh Long - Điểm đến bình yên ở Đồng bằng sông Cửu Long", "THVL Tổng Hợp", ""),
        ("Bến Tre", "AELdXndq0Ao", 184, "Thành phố Bến Tre - Xứ dừa miền Tây", "OziTraveler", "Cồn Phụng, Chợ Lách"),
        ("Trà Vinh", "VbxvGior9m4", 191, "Trà Vinh, thành phố xanh của miền Tây", "OziTraveler", "Cầu Kè"),
    ],
    "Đồng Tháp": [
        ("Đồng Tháp", "VCH_hB05r2Q", 165, "Du lịch Đồng Tháp mới - Sinh thái, văn hóa, lịch sử", "VTV4", ""),
        ("Tiền Giang", "tUYuZEGeQuE", 159, "Chùa Vĩnh Tràng, Tiền Giang", "OziTraveler", "Mỹ Tho, Cái Bè, Gò Công"),
    ],
    "An Giang": [
        ("An Giang", "Ubx6JxFf_88", 123, "An Giang – Chạm để cảm nhận", "An Giang Promotion", ""),
        ("Kiên Giang", "hvfoPqXD6l4", 222, "Khám phá Kiên Giang từ trên cao", "OziTraveler", "Rạch Giá, Hà Tiên, Nam Du, Hòn Sơn"),
        ("Phú Quốc", "IxLEvNpYAc0", 206, "Phu Quoc Island, Vietnam", "OziTraveler", ""),
    ],
    "Cà Mau": [
        ("Cà Mau", "xA8lT1izQ4Y", 134, "Cà Mau - Điểm đến du lịch", "Cà Mau", ""),
        ("Bạc Liêu", "hOyVoRPywWE", 138, "Cảnh đẹp Bạc Liêu từ trên cao", "TrunGo Flycam", "Gành Hào"),
    ],
}


INTRO_PLAYER = """<!DOCTYPE html><html lang="vi"><meta charset="utf-8"><style>
body { margin: 0; font: 14px "Be Vietnam Pro", system-ui, sans-serif; color: #17353A; }
.box { position: relative; padding-top: 56.25%; border-radius: 12px; overflow: hidden; background: #0A2C30; }
.box iframe { position: absolute; inset: 0; width: 100%; height: 100%; border: 0; }
.bar { display: flex; flex-wrap: wrap; gap: 8px; margin-top: 8px; }
button { font: inherit; font-weight: 600; padding: 7px 14px; border-radius: 99px; border: 1px solid #BFD3CD; background: #fff; color: #17353A; cursor: pointer; }
button[aria-pressed=true] { background: #1F6F6B; border-color: #1F6F6B; color: #fff; }
button:focus-visible { outline: 3px solid #E0A030; outline-offset: 2px; }
</style>
<div class="box"><iframe id="yt" title="Video giới thiệu" allow="autoplay; encrypted-media; picture-in-picture; fullscreen" allowfullscreen
 referrerpolicy="strict-origin-when-cross-origin"
 src="https://www.youtube.com/embed/__ID__?enablejsapi=1&mute=1&rel=0&playsinline=1"></iframe></div>
<div class="bar"><button id="nhac" aria-pressed="true">🎵 Nhạc nền</button><button id="goc" aria-pressed="false">🔊 Tiếng gốc của video</button></div>
<audio id="song" loop preload="auto" src="data:audio/mpeg;base64,__SONG__"></audio>
<script>
// Nhạc chạy và dừng theo video. Khi dùng nhạc nền thì video tắt tiếng, để hai bên không chồng nhau.
const yt = document.getElementById("yt"), song = document.getElementById("song"),
      nhac = document.getElementById("nhac"), goc = document.getElementById("goc"), home = "https://www.youtube.com";
let music = true, playing = false, heard = false, asked = 0;
const send = (message) => yt.contentWindow.postMessage(JSON.stringify(message), home);
const order = (func) => send({ event: "command", func: func, args: [] });
const show = () => {
  nhac.setAttribute("aria-pressed", music); goc.setAttribute("aria-pressed", !music);
  nhac.textContent = "🎵 Nhạc nền";
  if (!(music && playing)) return song.pause();
  if (song.paused) song.play().catch((e) => { if (e.name === "NotAllowedError") nhac.textContent = "🎵 Bấm để bật nhạc"; });
};
const pick = (useMusic) => { music = useMusic; asked = Date.now(); order(music ? "mute" : "unMute"); show(); };
nhac.onclick = () => pick(true); goc.onclick = () => pick(false);
const hello = setInterval(() => heard ? clearInterval(hello) : send({ event: "listening", id: 1, channel: "widget" }), 300);
window.addEventListener("message", (e) => {
  if (e.origin !== home || e.source !== yt.contentWindow) return;
  let data; try { data = JSON.parse(e.data); } catch (error) { return; }
  heard = true;
  const info = data.info;
  if (!info || typeof info !== "object") return;
  let changed = false;
  if (typeof info.playerState === "number") { const now = info.playerState === 1; changed = now !== playing; playing = now; }
  // Người xem tự bật tiếng ngay trên video thì nhường cho tiếng gốc
  if (info.muted === false && music && playing && Date.now() - asked > 1500) { music = false; changed = true; }
  if (changed) show();
});
// Khung cao vừa bằng video, dù xem trên máy tính hay điện thoại
const fit = () => { try { window.frameElement.style.height = document.querySelector(".bar").getBoundingClientRect().bottom + 6 + "px"; } catch (e) {} };
new ResizeObserver(fit).observe(document.querySelector(".box")); fit();
// Nhạc nhỏ dần ở hai đầu, để đoạn lặp lại nghe êm
setInterval(() => { if (song.duration) song.volume = .55 * Math.max(0, Math.min(1, song.currentTime / 1.5, (song.duration - song.currentTime) / 2.5)); }, 100);
</script></html>"""
INTRO_SONG_BYTES = 1_000_000  # chỉ gửi khoảng một phút nhạc rồi lặp lại, để video mở nhanh


@st.cache_data(show_spinner=False, max_entries=4)
def _intro_song(file, modified):
    with zipfile.ZipFile(MUSIC_FILE) as pack, pack.open(file) as song:
        return base64.b64encode(song.read(INTRO_SONG_BYTES)).decode()


def intro_player(video_id):
    """Phát video kèm nhạc có sẵn; trả về bài nhạc đang dùng, hoặc None nếu máy không có tệp nhạc."""
    songs = list(ready_music().values())
    try:
        song = songs[sum(map(ord, video_id)) % len(songs)]
        body = _intro_song(song["file"], os.path.getmtime(MUSIC_FILE))
    except (ZeroDivisionError, OSError, KeyError, zipfile.BadZipFile):
        st.video(f"https://www.youtube.com/watch?v={video_id}")
        return None
    run_page(INTRO_PLAYER.replace("__ID__", video_id).replace("__SONG__", body), 330)
    return song


def video_for(province, query):
    """(số thứ tự video hợp với từ khóa, người dùng có đang tìm đúng tỉnh hay vùng này không)."""
    q = _norm(query.strip())
    if len(q) < 2:
        return 0, False
    videos = PROVINCE_VIDEOS.get(province, [])
    # Khớp cả tên trước, để "Hà Nam" không bị nhầm với tên khác có chứa nó
    for same in (lambda name: q == name, lambda name: q in name):
        for number, video in enumerate(videos):
            if any(same(_norm(name)) for name in [video[0], *filter(None, video[5].split(", "))]):
                return number, True
    return 0, any(q in _norm(name) for name in DESTINATIONS[province].get("aka", []))


def show_province_video(province, query, only=False):
    """Video giới thiệu: mở sẵn khi tìm đúng tỉnh; còn lại bấm mới tải, để trang mở nhanh."""
    videos = PROVINCE_VIDEOS.get(province)
    if not videos:
        return
    number, asked = video_for(province, query)
    # Khóa có kèm từ khóa, để tìm nơi khác thì video đổi theo
    key = f"{province}_{_norm(query.strip())}"
    if not st.toggle(f"🎬 Video giới thiệu {province}", value=asked and only, key=f"intro_on_{key}"):
        return
    if len(videos) > 1:
        number = st.radio("Chọn vùng", range(len(videos)), index=number, horizontal=True, key=f"intro_pick_{key}",
                          label_visibility="collapsed", format_func=lambda i: videos[i][0])
    area, video_id, seconds, title, channel, _ = videos[number]
    link = f"https://www.youtube.com/watch?v={video_id}"
    more = "https://www.youtube.com/results?search_query=" + quote_plus(f"du lịch {area}")
    left, right = st.columns([3, 2])
    with left:
        song = intro_player(video_id)
    credit = (f"""<div class="c">Nhạc nền: "{html.escape(song['title'])}" - {html.escape(song['artist'])}
            ({html.escape(song['site'])}), đã cắt ngắn. Giấy phép <a class="cc" href="{html.escape(song['link'])}"
            target="_blank" rel="noopener">CC {html.escape(song['license'])}</a></div>""" if song else "")
    with right:
        show_html(f"""
        <div class="intro">
            <div class="n">{html.escape(area)}</div>
            <div class="t">{html.escape(title)}</div>
            <div class="c">Kênh {html.escape(channel)} trên YouTube, dài {seconds // 60}:{seconds % 60:02d}</div>
            <a href="{link}" target="_blank" rel="noopener">Mở trên YouTube</a>
            <a href="{html.escape(more)}" target="_blank" rel="noopener">Tìm video khác về {html.escape(area)}</a>
            {credit}
        </div>
        """)


def _add_place_form(data, ap):
    """Form thêm địa điểm và chi phí vào lịch trình."""
    trips = data["trips"]

    names = [f"{t['name']} ({t['destination']})" for t in trips]

    idx = st.selectbox(
        "✈️ Chọn chuyến đi",
        range(len(names)),
        format_func=lambda i: names[i],
        key="explore_trip_sel"
    )

    trip = trips[idx]
    days = get_trip_days(trip)

    st.markdown(
        f"Thêm **{ap['place']}** ({ap['city']}) "
        f"vào chuyến **{trip['name']}**"
    )

    photo = photo_html(ap["place"], ap["city"], ap.get("category", ""))
    show_html(f'<div class="big">{photo}</div>')

    price = suggest_price(ap["place"], ap.get("category", ""))
    if price:
        source = ("Giá tra trên mạng tháng 12/2026, có thể đã thay đổi."
                  if price[3] else "Giá ước tính, nên hỏi lại trước khi đi.")
        show_html(f"""
        <div class="price-tip">
            <div class="l">Giá gợi ý cho một người</div>
            <div class="v">{html.escape(price_text(price))}</div>
            <div class="n">{source}</div>
        </div>
        """)

    show_html(address_box(ap["place"], ap["city"], ap.get("category", "")))
    shops = place_info(ap["place"], ap["city"]).get("e", [])

    with st.form("add_from_explore"):

        shop = None
        if shops:
            shop = st.selectbox("🍜 Chọn quán", shops + [None], format_func=shop_text)

        day = st.selectbox(
            "📅 Ngày",
            days,
            format_func=lambda d: (
            f"Ngày {days.index(d) + 1}, "
            f"{datetime.strptime(d, '%Y-%m-%d'):%d/%m/%Y}")
        )

        c1, c2 = st.columns(2)

        with c1:
            st_time = st.time_input(
                "Bắt đầu",
                value=datetime.strptime("09:00", "%H:%M").time()
            )

        with c2:
            en_time = st.time_input(
                "Kết thúc",
                value=datetime.strptime("10:00", "%H:%M").time()
            )

        note = st.text_input(
            "📝 Ghi chú",
            placeholder="Không bắt buộc"
        )

        # ================= CHI PHÍ =================
        st.markdown("### 💰 Dự toán chi phí")

        # Số người tham gia
        so_nguoi = st.number_input(
            "👥 Số người tham gia",
            min_value=1,
            value=int(trip.get("members", 1)),
            step=1
        )

        # Giá tiền một người
        gia_moi_nguoi = st.number_input(
            "💵 Chi phí cho một người (VNĐ)",
            min_value=0,
            value=price_middle(price) if price else 0,
            step=5000,
            help="Đã điền sẵn theo giá gợi ý. Bạn có thể sửa lại."
        )

        tong_tien = int(so_nguoi * gia_moi_nguoi)

        st.info(
            f"🧮 Tổng chi phí: **{tong_tien:,.0f} VNĐ**"
        )

        ok = st.form_submit_button(
            "➕ Thêm vào lịch trình",
            type="primary",
            use_container_width=True
        )

    if ok:
        s_str = st_time.strftime("%H:%M")
        e_str = en_time.strftime("%H:%M")

        if time_to_min(s_str) >= time_to_min(e_str):
            st.error("Giờ kết thúc phải sau giờ bắt đầu!")
            return

        trip.setdefault("schedule", {}).setdefault(day, [])

        if has_conflict(trip["schedule"][day], s_str, e_str):
            st.error("⚠️ Trùng thời gian với hoạt động khác!")
            return

        # Lưu số người của chuyến đi
        

        # Lưu hoạt động và chi phí
        activity = {
            "id": str(uuid.uuid4()),
            "start_time": s_str,
            "end_time": e_str,
            "name": ap["place"],
            "location": ap["city"],
            "note": note,
            "category": ap.get("category", ""),
            "price_per_person": int(gia_moi_nguoi),
            "total_cost": int(gia_moi_nguoi * so_nguoi)
        }
        if shop:
            set_shop(activity, shop)
        trip["schedule"][day].append(activity)

        save_data(data)

        st.session_state.pop("add_place", None)

        st.session_state["explore_msg"] = (
            f"✅ Đã thêm {ap['place']} vào chuyến "
            f"{trip['name']} ({day}). "
            f"Chi phí dự kiến: {tong_tien:,.0f} VNĐ."
        )

        st.rerun()



# st.dialog có từ Streamlit 1.37+. Bản cũ hơn sẽ dùng form hiển thị trực tiếp.
if hasattr(st, "dialog"):
    @st.dialog("➕ Thêm vào lịch trình")
    def _add_place_dialog(data, ap):
        _add_place_form(data, ap)
else:
    _add_place_dialog = None


def page_explore(data):
    trips = data["trips"]

    # ==================== HERO ====================
    hero("phoco", "Khám phá Việt Nam",
         "Tìm điểm tham quan, món ngon, khu vui chơi và nơi nghỉ dưỡng, "
         "rồi thêm thẳng vào lịch trình.", page="explore")

    if "explore_msg" in st.session_state:
        st.success(st.session_state.pop("explore_msg"))

    # ==================== FILTERS ====================
    f1, f2, f3 = st.columns([2, 1, 1])
    with f1:
        search = st.text_input(
            "🔎 Tìm theo tỉnh/thành, địa danh hoặc tên địa điểm",
            key="explore_search",
            placeholder="VD: Đà Lạt, Phong Nha, bánh mì, resort..."
        )
    with f2:
        category = st.selectbox("Phân loại", list(EXPLORE_CAT_FILTER.keys()),
                                key="explore_category")
    with f3:
        region = st.selectbox("Khu vực", EXPLORE_REGION_FILTER,
                              key="explore_region")

    results = explore_search_results(search, EXPLORE_CAT_FILTER[category], region)
    n_places = sum(len(v) for v in results.values())

    # ==================== STATS ====================
    stats = [
        ("Tỉnh/thành", len(DESTINATIONS)),
        ("Địa điểm",
         sum(len(info.get(c, [])) for info in DESTINATIONS.values()
             for c in EXPLORE_CATS)),
        ("Kết quả phù hợp", f"{n_places} địa điểm, {len(results)} tỉnh"),
    ]
    stats_strip(stats)

    if not trips:
        st.info("💡 Bạn chưa có chuyến đi nào. Hãy tạo chuyến đi ở mục "
                "**Chuyến đi của tôi** để thêm địa điểm vào lịch trình.")

    # Fallback cho Streamlit cũ không có st.dialog
    if _add_place_dialog is None and "add_place" in st.session_state and trips:
        with st.container(border=True):
            _add_place_form(data, st.session_state.add_place)
            if st.button("Hủy", key="cancel_add_place"):
                del st.session_state.add_place
                st.rerun()

    if not results:
        st.info("Không tìm thấy địa điểm nào. Thử từ khóa khác hoặc bỏ bộ lọc nhé!")
        return

    # ==================== PAGINATION ====================
    provs = list(results.keys())
    total_pages = max(1, -(-len(provs) // EXPLORE_PER_PAGE))
    page_no = 1
    if total_pages > 1:
        p1, p2 = st.columns([3, 1])
        with p2:
            page_no = st.selectbox("Trang", list(range(1, total_pages + 1)),
                                   key=f"explore_page_{total_pages}")
        first = (page_no - 1) * EXPLORE_PER_PAGE
        with p1:
            section_title(
                f'Tỉnh/thành {first + 1}–{min(first + EXPLORE_PER_PAGE, len(provs))} '
                f'trên {len(provs)}')
    page_provs = provs[(page_no - 1) * EXPLORE_PER_PAGE: page_no * EXPLORE_PER_PAGE]

    # ==================== RESULTS ====================
    for prov in page_provs:
        info = DESTINATIONS[prov]
        items = results[prov]
        aka = info.get("aka", [])
        aka_html = (f'<div class="pa">Gồm cả: {html.escape(", ".join(aka))}</div>'
                    if aka else "")
        shade = "linear-gradient(90deg, rgba(10,44,48,.92), rgba(10,44,48,.6) 50%, transparent 80%)"
        show_html(f"""
        <div class="phead" style="{scene_style(prov, shade)}">
            <div>
                <div class="pn">{html.escape(prov)}</div>
                {aka_html}
            </div>
            <div class="rb">{html.escape(info.get('region', ''))}, {len(items)} địa điểm</div>
        </div>
        """)

        show_province_video(prov, search, only=sum(video_for(p, search)[1] for p in page_provs) == 1)

        total = len(items)
        is_open = prov in st.session_state.get("explore_open", set())
        if total > EXPLORE_PREVIEW and len(results) > 1 and not is_open:
            items = preview_items(items)

        for row in range(0, len(items), 3):
            cols = st.columns(3)
            for col, (cat, place) in zip(cols, items[row:row + 3]):
                emoji, cat_label, bg, fg = EXPLORE_CATS[cat]
                price = suggest_price(place, cat)
                price_line = html.escape(price_text(price)) if price else ""
                with col:
                    show_html(f"""
                    <div class="pcard">
                        {photo_html(place, prov, cat)}
                        <div class="row">
                        <div class="pemoji" style="background:{bg}">{emoji}</div>
                        <div>
                            <div class="pname">{html.escape(place)}</div>
                            <div class="pcat" style="color:{fg}">{cat_label}</div>
                            <div class="pprice">{price_line}</div>
                            {address_line(place, prov, cat)}
                        </div>
                        </div>
                    </div>
                    """)
                    if st.button("➕ Thêm vào lịch trình",
                                 key=f"add_{prov}_{cat}_{place}",
                                 use_container_width=True,
                                 disabled=not trips):
                        ap = {
    "city": prov,
    "place": place,
    "category": cat
}
                        if _add_place_dialog is not None:
                            _add_place_dialog(data, ap)
                        else:
                            st.session_state.add_place = ap
                            st.rerun()

        if len(items) < total:
            st.button(f"Xem tất cả {total} địa điểm ở {prov}",
                      key=f"more_{prov}", on_click=expand_province, args=(prov,))

    st.caption("Vị trí và địa chỉ: Overture Maps Foundation, © những người đóng góp OpenStreetMap, "
               "Wikipedia. Địa chỉ ghi theo phường, xã mới. Dữ liệu có thể đã cũ, "
               "nên bấm vào địa chỉ để xem lại trên Google Maps trước khi đi.")

# ==================== PAGE 3: MY TRIPS ====================
TRIP_STATUS_STYLE = {
    "Sắp tới": ("#FDF0CF", "#7A5000"),
    "Đang diễn ra": ("#D6F0E2", "#12613F"),
    "Đã kết thúc": ("#E8ECEB", "#4C5B5C"),
}


def _trip_dates(trip):
    return (datetime.strptime(trip["start_date"], "%Y-%m-%d").date(),
            datetime.strptime(trip["end_date"], "%Y-%m-%d").date())


def trip_status(trip):
    s, e = _trip_dates(trip)
    today = date.today()
    if today < s:
        return "Sắp tới"
    if today > e:
        return "Đã kết thúc"
    return "Đang diễn ra"


def trip_ticket_html(trip):
    """Vé hành trình nằm ngang ở trang chủ."""
    s, e = _trip_dates(trip)
    status = trip_status(trip)
    bg, fg = TRIP_STATUS_STYLE[status]
    n_acts = sum(len(v) for v in trip.get("schedule", {}).values())
    return f"""
    <div class="ticket">
        <div class="pic" style="{scene_style(trip['destination'])}"></div>
        <div class="info">
            <div class="dest">{html.escape(trip['destination'])}</div>
            <div class="tname">{html.escape(trip['name'])}</div>
            <div class="kv">
                <div><small>Ngày đi</small><b>{s:%d/%m/%Y}</b></div>
                <div><small>Ngày về</small><b>{e:%d/%m/%Y}</b></div>
                <div><small>Hoạt động</small><b>{n_acts}</b></div>
            </div>
        </div>
        <div class="stub">
            <span class="tbadge" style="background:{bg};color:{fg}">{status}</span>
            <small>Ngân sách</small>
            <b class="money">{trip.get('budget', 0):,.0f} đ</b>
            <small>{trip.get('members', 1)} người</small>
        </div>
    </div>
    """


TICKET_SLOTS = {
    "go_flight": ("✈️", "Chiều đi"), "go_bus": ("🚌", "Chiều đi"),
    "back_flight": ("✈️", "Chiều về"), "back_bus": ("🚌", "Chiều về"),
    "own_flight": ("✈️", "Giá vé máy bay"), "own_bus": ("🚌", "Giá vé xe"),  # giá người dùng tự nhập
}


def trip_tickets(trip):
    """Vé đã chọn của chuyến: {ô vé: thông tin}. Mỗi chiều có tối đa một vé máy bay và một vé xe,
    thêm hai ô giá tự nhập."""
    saved = trip.get("tickets")
    if not isinstance(saved, dict):
        return {}
    return {slot: saved[slot] for slot in TICKET_SLOTS
            if isinstance(saved.get(slot), dict) and isinstance(saved[slot].get("price_per_person"), int)}


def ticket_cost(trip):
    """Tiền vé đã chọn cho mỗi người."""
    return sum(ticket["price_per_person"] for ticket in trip_tickets(trip).values())


def trip_planned_cost(trip):
    """Tổng chi phí vé đã chọn và các hoạt động trong những ngày đi, tính cho cả nhóm."""
    s, e = _trip_dates(trip)
    members = int(trip.get("members", 1) or 1)
    schedule = trip.get("schedule") or {}
    return members * ticket_cost(trip) + members * sum(
        int(activity.get("price_per_person", 0) or 0)
        for day, activities in schedule.items()
        if str(s) <= day <= str(e)
        for activity in activities or []
    )


def trip_card_html(trip):
    s, e = _trip_dates(trip)
    n_days = (e - s).days + 1
    status = trip_status(trip)
    bg, fg = TRIP_STATUS_STYLE[status]
    budget = trip.get("budget", 0)
    planned = trip_planned_cost(trip)
    n_acts = sum(len(v) for v in trip.get("schedule", {}).values())
    pct = planned / budget * 100 if budget else 0
    over = bool(budget) and planned > budget
    bar_color = "#C8402A" if over else "#1F6F6B"
    cost_label = f"Chi phí dự kiến {planned:,.0f} đ"
    if over:
        cost_label += f" (vượt ngân sách {planned - budget:,.0f} đ)"
    elif budget:
        cost_label += f" ({pct:.0f}% ngân sách)"

    return f"""
    <div class="tcard">
        <div class="pic" style="{scene_style(trip['destination'])}">
            <span class="tbadge" style="background:{bg};color:{fg}">{status}</span>
        </div>
        <div class="body">
            <div class="dest">{html.escape(trip['destination'])}</div>
            <div class="tname">{html.escape(trip['name'])}</div>
            <div class="kv">
                <div><small>Ngày đi</small><b>{s:%d/%m/%Y}</b></div>
                <div><small>Ngày về</small><b>{e:%d/%m/%Y}</b></div>
                <div><small>Thời gian</small><b>{n_days} ngày</b></div>
            </div>
            <div class="cut"><div class="kv">
                <div><small>Thành viên</small><b>{trip.get('members', 1)} người</b></div>
                <div><small>Hoạt động</small><b>{n_acts}</b></div>
                <div><small>Ngân sách</small><b>{budget:,.0f} đ</b></div>
            </div></div>
            <div class="tbar"><div style="width:{min(pct, 100):.0f}%;background:{bar_color}"></div></div>
            <div class="tbar-label">{cost_label}</div>
        </div>
    </div>
    """


def page_trips(data):
    trips = data["trips"]

    # ==================== HERO ====================
    hero("nui", "Chuyến đi của tôi",
         "Tạo mới, chỉnh sửa và theo dõi mọi hành trình tại một nơi.", page="trips")
    guest_notice()

    # ==================== STATS ====================
    upcoming = sum(1 for t in trips if trip_status(t) == "Sắp tới")
    total_members = sum(t.get("members", 1) for t in trips)
    total_budget = sum(t.get("budget", 0) for t in trips)

    stats = [
        ("Chuyến đi", len(trips)),
        ("Sắp tới", upcoming),
        ("Thành viên", total_members),
        ("Tổng ngân sách", f"{total_budget:,.0f} đ"),
    ]
    stats_strip(stats)

    # ==================== CREATE ====================
    section_title("Tạo chuyến đi mới")
    with st.expander("Nhập thông tin chuyến đi", expanded=not trips):
        with st.form("create_trip"):
            c1, c2 = st.columns(2)
            with c1:
                name = st.text_input("Tên chuyến đi *")
                destination = st.text_input("Địa điểm *")
            with c2:
                start = st.date_input("Ngày đi", value=date.today())
                end = st.date_input("Ngày về", value=date.today() + timedelta(days=2))
            c3, c4 = st.columns(2)
            with c3:
                budget = st.number_input("Ngân sách (VNĐ)", min_value=0,
                                         value=5_000_000, step=500_000)
            with c4:
                members = st.number_input("Số thành viên", min_value=1, value=1, step=1)
            if st.form_submit_button("Tạo chuyến đi", type="primary"):
                if not name or not destination:
                    st.error("Vui lòng nhập tên và địa điểm!")
                elif start > end:
                    st.error("Ngày về phải sau ngày đi!")
                else:
                    data["trips"].append({
                        "id": str(uuid.uuid4()),
                        "name": name, "destination": destination,
                        "start_date": str(start), "end_date": str(end),
                        "budget": float(budget), "members": int(members),
                        "schedule": {}, "expenses": [],
                        "packing": [], "documents": [], "tasks": [],
                        "created_at": datetime.now().isoformat()
                    })
                    save_data(data)
                    st.success("Đã tạo chuyến đi!")
                    st.rerun()

    # ==================== LIST ====================
    section_title("Chuyến đi đã lưu")

    if not trips:
        st.info("Chưa có chuyến đi nào. Hãy tạo chuyến đi đầu tiên!")
        return

    f1, f2 = st.columns([2, 1])
    with f1:
        keyword = st.text_input("🔎 Tìm theo tên hoặc địa điểm",
                                key="trip_search").strip().lower()
    with f2:
        status_filter = st.selectbox(
            "Trạng thái",
            ["Tất cả", "Sắp tới", "Đang diễn ra", "Đã kết thúc"],
            key="trip_status_filter"
        )

    shown = [
        t for t in trips
        if (status_filter == "Tất cả" or trip_status(t) == status_filter)
        and keyword in f"{t['name']} {t['destination']}".lower()
    ]
    shown.sort(key=lambda t: t["start_date"])

    if not shown:
        st.info("Không có chuyến đi nào khớp bộ lọc.")

    for row in range(0, len(shown), 2):
        cols = st.columns(2)
        for col, trip in zip(cols, shown[row:row + 2]):
            with col:
                show_html(trip_card_html(trip))
                b1, b2, b3 = st.columns(3)
                with b1:
                    st.button("📅 Lịch trình", key=f"sched_{trip['id']}",
                              use_container_width=True,
                              on_click=go_to_schedule, args=(trip["id"],))
                with b2:
                    if st.button("✏️ Sửa", key=f"edit_{trip['id']}",
                                 use_container_width=True):
                        st.session_state.edit_trip_id = trip["id"]
                with b3:
                    if st.button("🗑️ Xóa", key=f"del_trip_{trip['id']}",
                                 use_container_width=True):
                        data["trips"] = [t for t in data["trips"]
                                         if t["id"] != trip["id"]]
                        if st.session_state.get("edit_trip_id") == trip["id"]:
                            del st.session_state["edit_trip_id"]
                        save_data(data)
                        st.rerun()

    # ==================== EDIT ====================
    if "edit_trip_id" in st.session_state:
        trip = next((t for t in data["trips"]
                     if t["id"] == st.session_state.edit_trip_id), None)
        if trip:
            section_title(f'Sửa chuyến đi: {html.escape(trip["name"])}')
            with st.container(border=True):
                with st.form("edit_trip"):
                    c1, c2 = st.columns(2)
                    with c1:
                        new_name = st.text_input("Tên", value=trip["name"])
                        new_dest = st.text_input("Địa điểm", value=trip["destination"])
                    with c2:
                        new_start = st.date_input(
                            "Ngày đi",
                            value=datetime.strptime(trip["start_date"], "%Y-%m-%d").date())
                        new_end = st.date_input(
                            "Ngày về",
                            value=datetime.strptime(trip["end_date"], "%Y-%m-%d").date())
                    c3, c4 = st.columns(2)
                    with c3:
                        new_budget = st.number_input(
                            "Ngân sách", min_value=0,
                            value=int(trip.get("budget", 0)), step=100_000)
                    with c4:
                        new_members = st.number_input(
                            "Thành viên", min_value=1,
                            value=int(trip.get("members", 1)))
                    if st.form_submit_button("💾 Lưu thay đổi", type="primary"):
                        if not new_name or not new_dest:
                            st.error("Vui lòng nhập tên và địa điểm!")
                        elif new_start > new_end:
                            st.error("Ngày về phải sau ngày đi!")
                        else:
                            trip["name"] = new_name
                            trip["destination"] = new_dest
                            trip["start_date"] = str(new_start)
                            trip["end_date"] = str(new_end)
                            trip["budget"] = float(new_budget)
                            trip["members"] = int(new_members)
                            save_data(data)
                            del st.session_state.edit_trip_id
                            st.success("Đã cập nhật!")
                            st.rerun()
                if st.button("Hủy", key="cancel_edit_trip"):
                    del st.session_state.edit_trip_id
                    st.rerun()



# ==================== PAGE 4: SCHEDULE ====================

# ==================== VỊ TRÍ VÀ DI CHUYỂN ====================
# Vị trí và địa chỉ, theo khóa "tên|tỉnh":
#   p: [vĩ độ, kinh độ], a: địa chỉ, k: 1 nếu vị trí chỉ là khu vực hoặc ước chừng,
#   e: các quán gợi ý cho món ăn (n: tên quán, a: địa chỉ, p: tọa độ), r: vùng đặc sản
POSITION_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "vi_tri.json")

# Đảo và vịnh phải đi tàu hoặc máy bay mới tới: (vĩ độ, kinh độ, bán kính km)
ISLANDS = [
    (10.22, 103.97, 36),   # Phú Quốc
    (8.70, 106.61, 20),    # Côn Đảo
    (15.38, 109.12, 10),   # Lý Sơn
    (20.98, 107.77, 12),   # Cô Tô
    (20.90, 107.50, 12),   # Quan Lạn
    (20.77, 107.02, 13),   # Cát Bà
    (20.87, 107.09, 6),    # Vịnh Hạ Long
    (10.52, 108.94, 10),   # Phú Quý
    (9.69, 104.36, 12),    # Nam Du
    (9.80, 104.64, 6),     # Hòn Sơn
    (15.95, 108.51, 6),    # Cù Lao Chàm
    (17.16, 107.34, 5),    # Cồn Cỏ
    (12.22, 109.25, 4),    # Hòn Tre
]


@st.cache_data
def _read_positions(modified):
    try:
        with open(POSITION_FILE, "r", encoding="utf-8") as f:
            raw = json.load(f)
    except (OSError, ValueError):
        return {}
    places = {}
    for key, info in raw.items():
        places[_norm(key)] = info
        places.setdefault(_norm(key.split("|")[0]), info)
    return places


def place_info(name, location=""):
    """Vị trí, địa chỉ và quán gợi ý của một địa điểm; {} nếu chưa có."""
    modified = os.path.getmtime(POSITION_FILE) if os.path.exists(POSITION_FILE) else 0
    places = _read_positions(modified)
    for key in (f"{name}|{location}", name):
        if _norm(key) in places:
            return places[_norm(key)]
    return {}


def activity_position(activity):
    """Trả về (vĩ độ, kinh độ) của hoạt động, hoặc None nếu chưa biết."""
    if activity.get("lat") is not None and activity.get("lon") is not None:
        return activity["lat"], activity["lon"]
    name = str(activity.get("name", ""))
    location = str(activity.get("location", ""))
    for info in (place_info(name, location), place_info(location), place_info(location.split(",")[0])):
        if "p" in info:
            return tuple(info["p"])
    return None


def activity_address(activity):
    """Địa chỉ cụ thể của hoạt động (kèm tên quán nếu đã chọn), hoặc chuỗi rỗng."""
    if activity.get("address"):
        venue = activity.get("venue")
        return f"{venue}, {activity['address']}" if venue else activity["address"]
    if activity.get("lat") is not None:
        return ""
    info = place_info(str(activity.get("name", "")), str(activity.get("location", "")))
    if not info.get("a"):
        return ""
    return f"{info['a']} (vị trí ước chừng)" if info.get("k") else info["a"]


def maps_search(*parts):
    """Link mở một nơi trên Google Maps."""
    query = ", ".join([p for p in parts if p] + ["Việt Nam"])
    return "https://www.google.com/maps/search/?" + urlencode({"api": 1, "query": query})


def _map_link(text, *parts):
    link = html.escape(maps_search(*parts), quote=True)
    return f'<a href="{link}" target="_blank">{html.escape(text)}</a>'


def address_line(place, province, category):
    """Dòng địa chỉ trên thẻ địa điểm, bấm vào sẽ mở Google Maps."""
    info = place_info(place, province)
    if info.get("e"):
        shop = info["e"][0]
        more = f" và {len(info['e']) - 1} quán khác" if len(info["e"]) > 1 else ""
        link = _map_link(f"{shop['n']}, {shop['a']}", shop["n"], shop["a"]) + more
    elif info.get("a"):
        prefix = "Khu vực " if info.get("k") else ""
        link = _map_link(prefix + info["a"], place, province if info.get("k") else info["a"])
    elif info.get("r"):
        link = "Đặc sản vùng " + _map_link(info["r"], place, info["r"])
    else:
        what = "Tìm quán" if category == "food" else "Tìm vị trí"
        link = _map_link(f"{what} trên Google Maps", place, province)
    return f'<div class="paddr">📍 {link}</div>'


def address_box(place, province, category):
    """Khung địa chỉ trong hộp thoại thêm địa điểm."""
    info = place_info(place, province)
    source = "Dữ liệu bản đồ mở, có thể đã cũ. Nên xem lại trên Google Maps trước khi đi."
    if info.get("e"):
        title = "Quán gợi ý"
        lines = [f"<b>{html.escape(shop['n'])}</b><br>{html.escape(shop['a'])} "
                 + _map_link("Xem bản đồ", shop["n"], shop["a"]) for shop in info["e"]]
    elif info.get("a"):
        title = "Khu vực" if info.get("k") else "Địa chỉ"
        lines = [html.escape(info["a"]) + " "
                 + _map_link("Xem bản đồ", place, province if info.get("k") else info["a"])]
        if info.get("k"):
            source = "Chỉ biết khu vực, vị trí trên bản đồ là ước chừng."
    else:
        title = "Vùng đặc sản" if info.get("r") else "Địa chỉ"
        lines = [html.escape(info.get("r") or f"Chưa có địa chỉ cụ thể ở {province}.") + " "
                 + _map_link("Tìm trên Google Maps", place, info.get("r") or province)]
        source = "Bấm vào link để tìm nơi bán gần bạn nhất." if category == "food" else ""
    body = "".join(f'<div class="v">{line}</div>' for line in lines)
    return (f'<div class="addr-tip"><div class="l">{title}</div>{body}'
            f'<div class="n">{source}</div></div>')


def shop_text(shop):
    return f"{shop['n']}, {shop['a']}" if shop else "Chưa chọn quán"


def set_shop(activity, shop):
    """Ghi quán đã chọn vào hoạt động."""
    activity["venue"], activity["address"] = shop["n"], shop["a"]
    activity["lat"], activity["lon"] = shop["p"]
    activity.pop("approx", None)
    if shop.get("k"):
        activity["approx"] = True  # tọa độ chỉ là khu vực, chỉ đường thì dùng tên và địa chỉ


def parse_position(text):
    """Đọc "21.0287, 105.8523" hoặc link Google Maps có sẵn tọa độ."""
    number = r"(-?\d{1,3}\.\d+)"
    for pattern in (rf"!3d{number}!4d{number}", rf"@{number},{number}",
                    rf"[?&](?:q|query|ll)={number},{number}", rf"^\s*\(?{number}\s*,\s*{number}\)?\s*$"):
        found = re.search(pattern, text.replace("%2C", ","))
        if found:
            lat, lon = float(found.group(1)), float(found.group(2))
            if -90 <= lat <= 90 and -180 <= lon <= 180:
                return lat, lon
    return None


def distance_km(a, b):
    """Khoảng cách theo đường chim bay."""
    lat1, lon1, lat2, lon2 = map(math.radians, (*a, *b))
    h = (math.sin((lat2 - lat1) / 2) ** 2
         + math.cos(lat1) * math.cos(lat2) * math.sin((lon2 - lon1) / 2) ** 2)
    return 12742 * math.asin(math.sqrt(h))


def _island(point):
    return next((i for i, (lat, lon, radius) in enumerate(ISLANDS)
                 if distance_km(point, (lat, lon)) <= radius), None)


def estimate_travel(a, b):
    """Trả về (km đường bộ, số phút, cách đi); số phút là None khi không ước lượng được."""
    km = distance_km(a, b) * 1.35  # đường bộ thường dài hơn đường chim bay khoảng 35%
    if _island(a) != _island(b):
        return km, None, "sea"
    if km > 500:
        return km, None, "air"
    speed = 20 if km < 5 else 30 if km < 30 else 45
    return km, max(5, int(round(km / speed * 60 / 5)) * 5), "road"


def duration_text(minutes):
    hours, rest = divmod(minutes, 60)
    return " ".join(([f"{hours} giờ"] if hours else []) + ([f"{rest} phút"] if rest or not hours else []))


def km_text(km):
    return "dưới 1 km" if km < 1 else f"{km:.0f} km"


def _maps_place(activity):
    if activity.get("approx") and activity.get("venue"):
        return f"{activity['venue']}, {activity.get('address', '')}, Việt Nam"
    if activity.get("lat") is not None and activity.get("lon") is not None:
        return f"{activity['lat']},{activity['lon']}"
    parts = [str(activity.get("name", "")), str(activity.get("location", "")), "Việt Nam"]
    return ", ".join(p for p in parts if p)


def maps_directions(activities):
    """Link chỉ đường Google Maps đi qua lần lượt các hoạt động."""
    places = [_maps_place(a) for a in activities]
    query = {"api": 1, "origin": places[0], "destination": places[-1]}
    if places[1:-1]:
        query["waypoints"] = "|".join(places[1:-1][:9])
    return "https://www.google.com/maps/dir/?" + urlencode(query)


def free_minutes(before, after):
    """Số phút trống giữa hai hoạt động, None nếu thiếu giờ."""
    try:
        return time_to_min(_pdf_start(after)) - time_to_min(before.get("end_time") or _pdf_start(before))
    except ValueError:
        return None


def travel_html(before, after):
    """Dòng quãng đường nằm giữa hai hoạt động liền nhau."""
    a, b = activity_position(before), activity_position(after)
    if not a or not b:
        return ""
    km, minutes, way = estimate_travel(a, b)
    late = ""
    if way == "sea":
        text = "Phải đi tàu hoặc máy bay, nhớ xem giờ chạy"
    elif way == "air":
        text = f"Khoảng {km_text(km)}, nên đi máy bay"
    elif distance_km(a, b) < .3:
        text = "Gần nhau, đi bộ được"
    else:
        text = f"Khoảng {km_text(km)}, đi xe chừng {duration_text(minutes)}"
        free = free_minutes(before, after)
        if free is not None and free < minutes:
            late = (f'<div class="late">Có thể không kịp: chỉ trống '
                    f'{duration_text(max(free, 0))} giữa hai hoạt động.</div>')
    link = html.escape(maps_directions([before, after]), quote=True)
    return (f'<div class="leg"><span>{text}</span> '
            f'<a href="{link}" target="_blank">Xem đường đi</a>{late}</div>')


DAY_COLORS = [[200, 64, 42], [31, 111, 107], [52, 80, 122], [138, 91, 0], [122, 59, 105], [63, 122, 52]]


def show_trip_map(trip, days, key):
    """Bản đồ các điểm đến, chọn xem từng ngày hoặc cả chuyến."""
    points = []
    for number, day in enumerate(days):
        for order, activity in enumerate(sorted(trip["schedule"][day], key=_pdf_minutes), start=1):
            place = activity_position(activity)
            if place:
                points.append({
                    "day": day, "lat": place[0], "lon": place[1], "order": str(order),
                    "name": html.escape(str(activity.get("name", ""))),
                    "when": html.escape(f"Ngày {number + 1}, {_pdf_start(activity)}"),
                    "address": html.escape(activity_address(activity)),
                    "color": DAY_COLORS[number % len(DAY_COLORS)],
                })
    if not points:
        st.info("Chưa có hoạt động nào có vị trí để hiện lên bản đồ.")
        return

    mapped = [day for day in days if any(p["day"] == day for p in points)]
    choice = st.selectbox(
        "🗺️ Xem bản đồ", mapped + ([""] if len(mapped) > 1 else []),
        format_func=lambda d: (f"Ngày {days.index(d) + 1}, {datetime.strptime(d, '%Y-%m-%d'):%d/%m/%Y}"
                               if d else "Cả chuyến đi"),
        key=f"map_day_{key}")
    shown = [p for p in points if not choice or p["day"] == choice]

    # Các chặng nối theo thứ tự trong ngày
    lines = [{"path": [[p["lon"], p["lat"]] for p in shown if p["day"] == day],
              "color": next(p["color"] for p in shown if p["day"] == day)}
             for day in mapped if sum(p["day"] == day for p in shown) > 1]

    lats, lons = [p["lat"] for p in shown], [p["lon"] for p in shown]
    # Độ rộng vùng cần thấy, tính theo độ; chiều cao bản đồ ngắn hơn chiều ngang
    span = max(max(lons) - min(lons), (max(lats) - min(lats)) * 2, .01)
    view = pdk.ViewState(latitude=(max(lats) + min(lats)) / 2, longitude=(max(lons) + min(lons)) / 2,
                         zoom=max(4, min(14, math.log2(360 / span) + .3)))
    st.pydeck_chart(pdk.Deck(
        initial_view_state=view,
        layers=[
            pdk.Layer("PathLayer", lines, get_path="path", get_color="color",
                      width_min_pixels=3, width_max_pixels=3),
            pdk.Layer("ScatterplotLayer", shown, get_position="[lon, lat]", get_fill_color="color",
                      get_line_color=[255, 255, 255], stroked=True, line_width_min_pixels=2,
                      radius_min_pixels=13, radius_max_pixels=13, pickable=True),
            pdk.Layer("TextLayer", shown, get_position="[lon, lat]", get_text="order",
                      get_size=14, get_color=[255, 255, 255]),
        ],
        tooltip={"html": "<b>{name}</b><br/>{when}<br/>{address}"},
    ))
    st.caption("Số trên bản đồ là thứ tự trong ngày. Vị trí và đường nối chỉ là ước chừng, "
               "khi đi hãy bấm \"Xem đường đi\" để dùng Google Maps. Dữ liệu vị trí: Overture Maps Foundation, "
               "© những người đóng góp OpenStreetMap, Wikipedia.")



# ==================== THỜI TIẾT ====================
# Dữ liệu Open-Meteo: miễn phí, không cần khóa, dùng cho mục đích phi thương mại.
FORECAST_URL = "https://api.open-meteo.com/v1/forecast"
ARCHIVE_URL = "https://archive-api.open-meteo.com/v1/archive"
FORECAST_DAYS = 16   # dự báo có tối đa 16 ngày, tính cả hôm nay
USUAL_YEARS = 5      # ngày xa hơn thì xem thời tiết các năm trước

# Nơi dùng để xem thời tiết: tên -> (vĩ độ, kinh độ)
WEATHER_TOWNS = {
    "HCM": (10.78, 106.70), "TPHCM": (10.78, 106.70), "Hà Nội": (21.03, 105.85), "Hải Phòng": (20.86, 106.68),
    "Hải Dương": (20.94, 106.33), "Cát Bà": (20.73, 107.05), "Đồ Sơn": (20.71, 106.79),
    "Tuyên Quang": (21.82, 105.21), "Hà Giang": (22.82, 104.98), "Đồng Văn": (23.28, 105.36),
    "Mèo Vạc": (23.16, 105.41), "Quản Bạ": (23.07, 104.99), "Hoàng Su Phì": (22.74, 104.68),
    "Na Hang": (22.35, 105.38), "Lào Cai": (22.48, 103.97), "Sapa": (22.34, 103.84), "Sa Pa": (22.34, 103.84),
    "Yên Bái": (21.71, 104.87), "Mù Cang Chải": (21.85, 104.09), "Bắc Hà": (22.54, 104.29),
    "Y Tý": (22.65, 103.63), "Nghĩa Lộ": (21.60, 104.51), "Tú Lệ": (21.79, 104.30),
    "Thái Nguyên": (21.59, 105.85), "Bắc Kạn": (22.15, 105.83), "Ba Bể": (22.41, 105.62),
    "Phú Thọ": (21.32, 105.40), "Việt Trì": (21.32, 105.40), "Vĩnh Phúc": (21.31, 105.60),
    "Vĩnh Yên": (21.31, 105.60), "Tam Đảo": (21.455, 105.64), "Hòa Bình": (20.82, 105.34),
    "Mai Châu": (20.66, 105.08), "Kim Bôi": (20.67, 105.53), "Bắc Ninh": (21.19, 106.07),
    "Bắc Giang": (21.27, 106.19), "Lục Ngạn": (21.38, 106.57), "Quảng Ninh": (20.95, 107.08),
    "Hạ Long": (20.95, 107.08), "Vân Đồn": (21.07, 107.42), "Cô Tô": (20.97, 107.76),
    "Móng Cái": (21.53, 107.97), "Yên Tử": (21.12, 106.74), "Cẩm Phả": (21.01, 107.29),
    "Bình Liêu": (21.53, 107.40), "Quan Lạn": (20.88, 107.49), "Ninh Bình": (20.25, 105.97),
    "Tràng An": (20.25, 105.92), "Tam Cốc": (20.22, 105.94), "Cúc Phương": (20.25, 105.71),
    "Tam Chúc": (20.55, 105.81), "Hà Nam": (20.54, 105.91), "Phủ Lý": (20.54, 105.91),
    "Nam Định": (20.43, 106.17), "Hưng Yên": (20.65, 106.05), "Thái Bình": (20.45, 106.34),
    "Cao Bằng": (22.67, 106.26), "Bản Giốc": (22.85, 106.72), "Pác Bó": (22.98, 106.05),
    "Lạng Sơn": (21.85, 106.76), "Mẫu Sơn": (21.85, 106.92), "Bắc Sơn": (21.90, 106.32),
    "Điện Biên": (21.39, 103.02), "Lai Châu": (22.39, 103.46), "Sìn Hồ": (22.36, 103.25),
    "Phong Thổ": (22.53, 103.35), "Sơn La": (21.33, 103.91), "Mộc Châu": (20.85, 104.64),
    "Tà Xùa": (21.30, 104.45), "Quỳnh Nhai": (21.70, 103.65), "Thanh Hóa": (19.81, 105.78),
    "Sầm Sơn": (19.74, 105.90), "Pù Luông": (20.46, 105.17), "Nghệ An": (18.68, 105.68),
    "Vinh": (18.68, 105.68), "Cửa Lò": (18.81, 105.72), "Con Cuông": (19.05, 104.88),
    "Kỳ Sơn": (19.40, 104.15), "Hà Tĩnh": (18.34, 105.90), "Thiên Cầm": (18.27, 106.10),
    "Quảng Trị": (16.75, 107.19), "Đông Hà": (16.82, 107.10), "Khe Sanh": (16.62, 106.73),
    "Quảng Bình": (17.47, 106.60), "Đồng Hới": (17.47, 106.60), "Phong Nha": (17.61, 106.31),
    "Cồn Cỏ": (17.16, 107.34), "Huế": (16.46, 107.59), "Lăng Cô": (16.23, 108.08), "Bạch Mã": (16.20, 107.86),
    "A Lưới": (16.28, 107.23), "Đà Nẵng": (16.06, 108.21), "Bà Nà": (15.997, 107.988),
    "Hội An": (15.88, 108.33), "Mỹ Sơn": (15.79, 108.11), "Cù Lao Chàm": (15.95, 108.51),
    "Quảng Nam": (15.57, 108.48), "Tam Kỳ": (15.57, 108.48), "Quảng Ngãi": (15.12, 108.80),
    "Lý Sơn": (15.38, 109.12), "Sa Huỳnh": (14.67, 109.07), "Kon Tum": (14.35, 108.00),
    "Măng Đen": (14.60, 108.28), "Gia Lai": (13.98, 108.00), "Pleiku": (13.98, 108.00),
    "Bình Định": (13.78, 109.22), "Quy Nhơn": (13.78, 109.22), "Khánh Hòa": (12.24, 109.19),
    "Nha Trang": (12.24, 109.19), "Cam Ranh": (11.91, 109.14), "Ninh Thuận": (11.57, 108.99),
    "Phan Rang": (11.57, 108.99), "Vĩnh Hy": (11.72, 109.20), "Lâm Đồng": (11.94, 108.44),
    "Đà Lạt": (11.94, 108.44), "Bảo Lộc": (11.55, 107.81), "Bình Thuận": (10.93, 108.10),
    "Phan Thiết": (10.93, 108.10), "Mũi Né": (10.95, 108.28), "La Gi": (10.66, 107.77),
    "Phú Quý": (10.52, 108.94), "Đắk Nông": (12.00, 107.69), "Gia Nghĩa": (12.00, 107.69),
    "Tà Đùng": (11.88, 107.93), "Đắk Lắk": (12.67, 108.04), "Buôn Ma Thuột": (12.67, 108.04),
    "Hồ Lắk": (12.42, 108.18), "Buôn Đôn": (12.89, 107.79), "Phú Yên": (13.09, 109.30),
    "Tuy Hòa": (13.09, 109.30), "Sông Cầu": (13.46, 109.22), "Sài Gòn": (10.78, 106.70),
    "Hồ Chí Minh": (10.78, 106.70), "Bình Dương": (10.98, 106.65), "Bà Rịa": (10.50, 107.17),
    "Vũng Tàu": (10.35, 107.08), "Hồ Tràm": (10.47, 107.39), "Côn Đảo": (8.69, 106.61),
    "Cần Giờ": (10.41, 106.95), "Củ Chi": (10.97, 106.49), "Cần Thơ": (10.03, 105.78),
    "Sóc Trăng": (9.60, 105.97), "Hậu Giang": (9.78, 105.47), "Vị Thanh": (9.78, 105.47),
    "Đồng Nai": (10.95, 106.82), "Biên Hòa": (10.95, 106.82), "Bình Phước": (11.53, 106.89),
    "Đồng Xoài": (11.53, 106.89), "Bù Gia Mập": (12.19, 107.20), "Cát Tiên": (11.42, 107.43),
    "Long Khánh": (10.93, 107.24), "Tây Ninh": (11.31, 106.10), "Núi Bà Đen": (11.38, 106.17),
    "Long An": (10.54, 106.41), "Tân An": (10.54, 106.41), "Mộc Hóa": (10.78, 105.94),
    "Vĩnh Long": (10.25, 105.97), "Bến Tre": (10.24, 106.38), "Trà Vinh": (9.94, 106.34),
    "Đồng Tháp": (10.36, 106.36), "Mỹ Tho": (10.36, 106.36), "Tiền Giang": (10.36, 106.36),
    "Cao Lãnh": (10.46, 105.63), "Sa Đéc": (10.29, 105.76), "Cái Bè": (10.34, 106.03),
    "Gò Công": (10.36, 106.67), "Tràm Chim": (10.68, 105.56), "An Giang": (10.37, 105.44),
    "Long Xuyên": (10.37, 105.44), "Châu Đốc": (10.70, 105.12), "Tịnh Biên": (10.60, 104.95),
    "Kiên Giang": (10.01, 105.08), "Rạch Giá": (10.01, 105.08), "Hà Tiên": (10.38, 104.49),
    "Phú Quốc": (10.22, 103.96), "Nam Du": (9.69, 104.36), "Cà Mau": (9.18, 105.15),
    "Đất Mũi": (8.61, 104.73), "U Minh": (9.41, 104.97), "Năm Căn": (8.76, 104.99),
    "Bạc Liêu": (9.29, 105.72),
}

# Mã thời tiết WMO -> (biểu tượng, mô tả)
WEATHER_CODES = {
    0: ("☀️", "Trời quang"), 1: ("🌤️", "Ít mây"), 2: ("⛅", "Có mây"), 3: ("☁️", "Nhiều mây"),
    45: ("🌫️", "Sương mù"), 48: ("🌫️", "Sương mù"),
    51: ("🌦️", "Mưa phùn nhẹ"), 53: ("🌦️", "Mưa phùn"), 55: ("🌧️", "Mưa phùn dày"),
    56: ("🌧️", "Mưa phùn lạnh"), 57: ("🌧️", "Mưa phùn lạnh"),
    61: ("🌦️", "Mưa nhỏ"), 63: ("🌧️", "Mưa vừa"), 65: ("🌧️", "Mưa to"),
    66: ("🌧️", "Mưa băng giá"), 67: ("🌧️", "Mưa băng giá"),
    71: ("🌨️", "Tuyết nhẹ"), 73: ("🌨️", "Có tuyết"), 75: ("🌨️", "Tuyết dày"), 77: ("🌨️", "Có tuyết"),
    80: ("🌦️", "Mưa rào nhẹ"), 81: ("🌧️", "Mưa rào"), 82: ("🌧️", "Mưa rào rất to"),
    85: ("🌨️", "Mưa tuyết"), 86: ("🌨️", "Mưa tuyết"),
    95: ("⛈️", "Có dông"), 96: ("⛈️", "Dông, có thể mưa đá"),
    97: ("⛈️", "Dông mạnh"), 99: ("⛈️", "Dông mạnh, mưa đá"),
}


def _daily(url, point, fields, **dates):
    """Gọi Open-Meteo, trả về danh sách mỗi ngày một dict."""
    reply = requests.get(url, timeout=8, params={
        "latitude": point[0], "longitude": point[1], "daily": ",".join(fields),
        "timezone": "Asia/Bangkok", **dates})
    reply.raise_for_status()
    daily = reply.json()["daily"]
    return [dict(zip(daily, values)) for values in zip(*daily.values())]


@st.cache_data(ttl=3 * 3600, show_spinner=False)
def get_forecast(point, today):
    """Dự báo từ hôm nay: {ngày: số liệu}. Lưu lại 3 giờ để không hỏi mạng liên tục."""
    fields = ("weather_code", "temperature_2m_max", "temperature_2m_min",
              "precipitation_probability_max", "precipitation_sum", "wind_speed_10m_max")
    rows = _daily(FORECAST_URL, point, fields, forecast_days=FORECAST_DAYS)
    return {row["time"]: row for row in rows
            if None not in (row["weather_code"], row["temperature_2m_max"], row["temperature_2m_min"])}


def _same_day(day, year):
    try:
        return day.replace(year=year)
    except ValueError:  # 29/2 của năm không nhuận
        return day.replace(year=year, day=28)


@st.cache_data(ttl=7 * 24 * 3600, show_spinner=False)
def get_usual_weather(point, first, last, this_year):
    """Thời tiết các năm trước vào cùng dịp: {"tháng-ngày": số liệu trung bình}.

    Mỗi ngày tính trên khoảng 3 ngày trước đến 3 ngày sau của từng năm.
    """
    first, last = date.fromisoformat(first), date.fromisoformat(last)
    span = last - first
    # Kho dữ liệu cũ chậm vài ngày, nên chỉ lấy những năm đã có đủ
    ready = date.today() - timedelta(days=10)
    starts = [_same_day(first, year) for year in range(this_year, this_year - USUAL_YEARS - 3, -1)]
    starts = [d for d in starts if d + span + timedelta(days=3) <= ready][:USUAL_YEARS]

    def load(start):
        return _daily(ARCHIVE_URL, point,
                      ("temperature_2m_max", "temperature_2m_min", "precipitation_sum"),
                      start_date=str(start - timedelta(days=3)),
                      end_date=str(start + span + timedelta(days=3)))

    with ThreadPoolExecutor(max_workers=USUAL_YEARS) as pool:
        years = list(pool.map(load, starts))

    usual = {}
    for offset in range(span.days + 1):
        rows = [row for year in years for row in year[offset:offset + 7] if None not in row.values()]
        if rows:
            usual[str(first + timedelta(days=offset))] = {
                "temperature_2m_max": sum(row["temperature_2m_max"] for row in rows) / len(rows),
                "temperature_2m_min": sum(row["temperature_2m_min"] for row in rows) / len(rows),
                "rainy": sum(row["precipitation_sum"] >= 1 for row in rows) / len(rows),
            }
    return usual


def find_town(text):
    """Tìm nơi xem thời tiết từ tên điểm đến người dùng gõ: (tên, tọa độ) hoặc None."""
    # Khớp cả dấu trước ("vịnh Hạ Long" không phải Vinh), rồi mới tới cách gõ không dấu
    for simplify in (str.lower, _norm):
        words = " ".join(re.findall(r"\w+", simplify(unicodedata.normalize("NFC", str(text)))))
        found = []
        for name, point in WEATHER_TOWNS.items():
            spot = f" {words} ".find(f" {simplify(name)} ")
            if spot >= 0:
                found.append((spot, -len(name), name, point))
        if found:
            return min(found)[2:]
    for part in [str(text), *re.split(r"[,;/]| - ", str(text))]:
        info = place_info(part.strip())
        if "p" in info:
            return part.strip(), tuple(info["p"])
    return None


def nearest_town(point):
    # Trùng tọa độ thì lấy tên đứng sau (tên thành phố, không phải tên tỉnh)
    name = min(reversed(WEATHER_TOWNS), key=lambda n: distance_km(point, WEATHER_TOWNS[n]))
    return (name, WEATHER_TOWNS[name]) if distance_km(point, WEATHER_TOWNS[name]) <= 45 else None


def weather_places(trip, days):
    """Nơi xem thời tiết của từng ngày: theo hoạt động trong ngày, không có thì theo điểm đến."""
    places = {}
    for day in days:
        counts = {}
        for activity in sorted(trip["schedule"][day], key=_pdf_minutes):
            point = activity_position(activity)
            town = (nearest_town(point) or (str(activity.get("name", "")), tuple(point))) if point else None
            if town:
                counts[town] = counts.get(town, 0) + 1
        if counts:
            places[day] = max(counts, key=counts.get)
    default = find_town(trip.get("destination", ""))
    known = [places[day] for day in days if day in places]
    before = None
    for day in days:
        before = places.get(day) or default or before or (known[0] if known else None)
        if before:
            places[day] = before
    return places


def load_weather(places):
    """Trả về ({ngày: (loại, số liệu)}, có lỗi mạng không); loại là "forecast" hoặc "usual"."""
    today = date.today()
    limit = today + timedelta(days=FORECAST_DAYS - 1)
    result, failed = {}, False
    for town in dict.fromkeys(places.values()):
        point = town[1]
        mine = [day for day in places if places[day] == town and day >= str(today)]
        near = [day for day in mine if day <= str(limit)]
        try:
            if near:
                forecast = get_forecast(point, str(today))
                result.update({day: ("forecast", forecast[day]) for day in near if day in forecast})
            far = [day for day in mine if day not in result]
            if far:
                usual = get_usual_weather(point, min(far), max(far), today.year)
                result.update({day: ("usual", usual[day]) for day in far if day in usual})
        except (requests.RequestException, ValueError, KeyError):
            failed = True
            break
    return result, failed


def weather_facts(kind, row):
    """(biểu tượng, mô tả, nhiệt độ, chuyện mưa, cảnh báo)"""
    degrees = f"{row['temperature_2m_min']:.0f}–{row['temperature_2m_max']:.0f}°C"
    if kind == "usual":
        share = round(row["rainy"], 1)
        icon, sky = (("🌧️", "Hay mưa") if share >= .5 else ("🌦️", "Thỉnh thoảng mưa") if share >= .2
                     else ("🌤️", "Ít mưa"))
        return icon, sky, degrees, f"Khoảng {share * 10:.0f}/10 ngày có mưa", ""
    icon, sky = WEATHER_CODES.get(row["weather_code"], ("🌡️", ""))
    chance = row.get("precipitation_probability_max")
    rain = f"Khả năng mưa {chance:.0f}%" if chance is not None else ""
    warn = []
    if row["weather_code"] >= 95:
        warn.append("dông")
    if (row.get("precipitation_sum") or 0) >= 50:
        warn.append("mưa rất to")
    if (row.get("wind_speed_10m_max") or 0) >= 50:
        warn.append("gió mạnh")
    return icon, sky, degrees, rain, f"Chú ý {', '.join(warn)}" if warn else ""


def fetch_weather(places):
    """Như load_weather, nhưng vừa lỗi mạng thì chưa hỏi lại ngay."""
    # Mất mạng thì nghỉ 5 phút mới hỏi lại, để trang không bị chậm ở mỗi lần bấm
    paused = st.session_state.get("weather_failed")
    if paused and datetime.now() - paused < timedelta(minutes=5):
        weather, failed = {}, True
    else:
        with st.spinner("Đang xem thời tiết..."):
            weather, failed = load_weather(places)
        if failed:
            st.session_state.weather_failed = datetime.now()
        else:
            st.session_state.pop("weather_failed", None)
    return weather, failed


def show_weather(trip, days):
    """Thẻ thời tiết từng ngày của chuyến đi; trả về số liệu để dùng ở phần chi tiết."""
    today = str(date.today())
    if days[-1] < today:
        st.info("Chuyến đi đã kết thúc nên không còn dự báo thời tiết.")
        return {}
    places = weather_places(trip, days)
    if not places:
        st.info("Chưa biết chuyến này đi đâu để xem thời tiết. Hãy sửa điểm đến thành tên tỉnh "
                "hoặc nơi du lịch, ví dụ Đà Lạt, hoặc thêm địa điểm vào lịch trình.")
        return {}

    weather, failed = fetch_weather(places)

    cards = []
    for number, day in enumerate(days, start=1):
        if day not in weather:
            continue
        kind, row = weather[day]
        icon, sky, degrees, rain, warn = weather_facts(kind, row)
        cards.append(
            f'<div class="{kind}"><b>Ngày {number}, {date.fromisoformat(day):%d/%m}</b>'
            f'{html.escape(places[day][0])}<div class="sky">{icon}</div>'
            f'<div class="deg">{degrees}</div><div>{sky}</div><div>{rain}</div>'
            + (f'<div class="warn">{warn}</div>' if warn else "") + "</div>")
    if cards:
        show_html(f'<div class="days-weather">{"".join(cards)}</div>')

    if failed:
        st.warning("Chưa lấy được đủ thời tiết. Có thể đang mất mạng hoặc trang dự báo đang bận, bạn thử lại sau ít phút nhé.")
        if st.button("Thử lại", key="weather_retry"):
            st.session_state.pop("weather_failed", None)
            st.rerun()

    notes = []
    if any(kind == "forecast" for kind, _ in weather.values()):
        notes.append("Dự báo có thể thay đổi, ngày càng xa càng kém chắc.")
    if any(kind == "usual" for kind, _ in weather.values()):
        notes.append(f"Ô viền đứt là ngày chưa có dự báo: số liệu trung bình {USUAL_YEARS} năm trước "
                     f"vào cùng dịp. Dự báo thật sẽ hiện khi còn khoảng {FORECAST_DAYS - 1} ngày nữa là tới.")
    if weather:
        st.caption(" ".join(notes) + " Dữ liệu: [Open-Meteo](https://open-meteo.com/) (CC BY 4.0).")
    return weather


def weather_line(weather, day):
    """Một dòng thời tiết ngắn ở đầu mỗi ngày trong lịch trình chi tiết."""
    if day not in weather:
        return ""
    kind, row = weather[day]
    icon, sky, degrees, rain, warn = weather_facts(kind, row)
    lead = "Thường" if kind == "usual" else "Dự báo"
    parts = [sky.lower(), degrees, rain[:1].lower() + rain[1:], warn[:1].lower() + warn[1:]]
    return f'<div class="day-weather">{icon} {lead}: {", ".join(p for p in parts if p)}</div>'


# ==================== XUẤT LỊCH TRÌNH PDF ====================


def _pdf_fonts():
    """Đăng ký font tiếng Việt, trả về (tên font thường, tên font đậm)."""
    base_dir = os.path.dirname(os.path.abspath(__file__))
    linux = "/usr/share/fonts/truetype/"
    candidates = {
        "ArialPDF": [
            os.path.join(base_dir, "Font", "DejaVuSans.ttf"),
            "C:/Windows/Fonts/arial.ttf",
            linux + "dejavu/DejaVuSans.ttf",
            linux + "liberation2/LiberationSans-Regular.ttf",
            linux + "liberation/LiberationSans-Regular.ttf",
        ],
        "ArialPDF-Bold": [
            os.path.join(base_dir, "Font", "DejaVuSans-Bold.ttf"),
            "C:/Windows/Fonts/arialbd.ttf",
            linux + "dejavu/DejaVuSans-Bold.ttf",
            linux + "liberation2/LiberationSans-Bold.ttf",
            linux + "liberation/LiberationSans-Bold.ttf",
        ],
    }
    for name, paths in candidates.items():
        path = next((p for p in paths if os.path.isfile(p)), None)
        if path and name not in pdfmetrics.getRegisteredFontNames():
            pdfmetrics.registerFont(TTFont(name, path))

    registered = pdfmetrics.getRegisteredFontNames()
    if "ArialPDF" not in registered:
        raise FileNotFoundError(
            "Không tìm thấy font tiếng Việt. "
            "Hãy thêm DejaVuSans.ttf vào thư mục Font."
        )
    return "ArialPDF", "ArialPDF-Bold" if "ArialPDF-Bold" in registered else "ArialPDF"


PDF_WEEKDAYS = ["Thứ Hai", "Thứ Ba", "Thứ Tư", "Thứ Năm", "Thứ Sáu", "Thứ Bảy", "Chủ Nhật"]


def _pdf_money(amount):
    """5000000 -> 5.000.000 đ"""
    return f"{amount:,.0f} đ".replace(",", ".")


def _pdf_start(activity):
    return str(activity.get("start_time") or activity.get("time") or "")


def _pdf_minutes(activity):
    """Dùng để xếp hoạt động theo giờ; hoạt động chưa có giờ nằm cuối ngày."""
    try:
        return time_to_min(_pdf_start(activity))
    except ValueError:
        return 24 * 60


def create_schedule_pdf(trip, days, packing=()):
    font, bold = _pdf_fonts()
    glyphs = pdfmetrics.getFont(font).face.charToGlyph

    ink = colors.HexColor("#17353A")
    teal = colors.HexColor("#1F6F6B")
    muted = colors.HexColor("#5B7075")
    rule = colors.HexColor("#CFDDDB")
    tint = colors.HexColor("#EEF5F3")
    red = colors.HexColor("#B23621")

    def style(name, size, color=ink, face=font, align=0, **extra):
        return ParagraphStyle(name, fontName=face, fontSize=size, leading=size * 1.4,
                              textColor=color, alignment=align, **extra)

    # alignment: 0 = trái, 2 = phải
    body = style("body", 9)
    body_bold = style("body_bold", 9, face=bold)
    number = style("number", 9, align=2)
    number_bold = style("number_bold", 9, face=bold, align=2)
    small = style("small", 8, muted)
    head = style("head", 8, teal, bold)
    head_right = style("head_right", 8, teal, bold, 2)
    section = style("section", 13, teal, bold, spaceBefore=18, spaceAfter=7, keepWithNext=1)
    title = style("title", 21, face=bold)
    subtitle = style("subtitle", 10.5, muted, spaceBefore=3, spaceAfter=12)

    def text(value):
        """Bỏ ký tự font không có (như emoji) để PDF không hiện ô vuông."""
        kept = "".join(ch for ch in unicodedata.normalize("NFC", str(value or ""))
                       if ch == "\n" or ord(ch) in glyphs)
        return xml_escape(kept.strip()).replace("\n", "<br/>")

    def show_date(day):
        return f"{datetime.strptime(day, '%Y-%m-%d'):%d/%m/%Y}"

    def weekday(day):
        return PDF_WEEKDAYS[datetime.strptime(day, "%Y-%m-%d").weekday()]

    # ---------- Tính số liệu ----------
    members = int(trip.get("members", 1) or 1)
    budget = float(trip.get("budget", 0) or 0)
    schedule = trip.get("schedule") or {}
    plan = {day: sorted(schedule.get(day) or [], key=_pdf_minutes) for day in days}

    def cost(activity):
        return int(activity.get("price_per_person", 0) or 0) * members

    day_cost = {day: sum(map(cost, plan[day])) for day in days}
    tickets = ticket_cost(trip) * members
    total = sum(day_cost.values()) + tickets
    count = sum(len(items) for items in plan.values())
    remaining = budget - total

    buffer = BytesIO()
    doc = SimpleDocTemplate(
        buffer, pagesize=A4,
        leftMargin=42, rightMargin=42, topMargin=42, bottomMargin=48,
        title=f"Lịch trình {trip.get('name', '')}", author="Travel Planner"
    )
    width = doc.width

    # Kiểu bảng chung: chỉ kẻ ngang, số tiền canh phải cho dễ so sánh
    grid = [
        ("BACKGROUND", (0, 0), (-1, 0), tint),
        ("LINEBELOW", (0, 0), (-1, 0), 1, teal),
        ("LINEBELOW", (0, 1), (-1, -1), 0.5, rule),
        ("VALIGN", (0, 0), (-1, -1), "TOP"),
        ("LEFTPADDING", (0, 0), (-1, -1), 6),
        ("RIGHTPADDING", (0, 0), (-1, -1), 6),
        ("TOPPADDING", (0, 0), (-1, -1), 5),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 6),
    ]
    total_row = [
        ("LINEABOVE", (0, -1), (-1, -1), 1, teal),
        ("BACKGROUND", (0, -1), (-1, -1), tint),
    ]

    def make_table(rows, shares, extra=()):
        table = Table(rows, colWidths=[width * s for s in shares], repeatRows=1, splitInRow=1)
        table.setStyle(TableStyle(grid + list(extra)))
        return table

    # ---------- Đầu trang ----------
    story = [
        Paragraph(text(trip.get("name")) or "Chuyến đi", title),
        Paragraph(f"Lịch trình chuyến đi {text(trip.get('destination'))}", subtitle),
    ]

    facts = [
        ("Thời gian", f"{show_date(days[0])}<br/>đến {show_date(days[-1])}"),
        ("Số ngày", f"{len(days)} ngày"),
        ("Số người", f"{members} người"),
        ("Ngân sách", _pdf_money(budget) if budget else "Chưa nhập"),
        ("Chi phí dự kiến", _pdf_money(total)),
    ]
    fact_table = Table(
        [[Paragraph(label, small) for label, _ in facts],
         [Paragraph(value, body_bold) for _, value in facts]],
        colWidths=[width * s for s in (.22, .14, .15, .235, .255)]
    )
    fact_table.setStyle(TableStyle([
        ("BACKGROUND", (0, 0), (-1, -1), tint),
        ("LINEABOVE", (0, 0), (-1, 0), 2, teal),
        ("VALIGN", (0, 0), (-1, -1), "TOP"),
        ("LEFTPADDING", (0, 0), (-1, -1), 9),
        ("RIGHTPADDING", (0, 0), (-1, -1), 4),
        ("TOPPADDING", (0, 0), (-1, 0), 9),
        ("BOTTOMPADDING", (0, 0), (-1, 0), 0),
        ("TOPPADDING", (0, 1), (-1, 1), 2),
        ("BOTTOMPADDING", (0, 1), (-1, 1), 10),
    ]))
    story.append(fact_table)

    # ---------- 1. Tổng quan ----------
    story.append(Paragraph("1. Tổng quan từng ngày", section))
    rows = [[Paragraph("Ngày", head), Paragraph("Thứ, ngày", head),
             Paragraph("Bắt đầu", head), Paragraph("Số hoạt động", head_right),
             Paragraph("Chi phí cả nhóm", head_right)]]
    for i, day in enumerate(days, start=1):
        first = _pdf_start(plan[day][0]) if plan[day] else ""
        rows.append([
            Paragraph(f"Ngày {i}", body_bold),
            Paragraph(f"{weekday(day)}, {show_date(day)}", body),
            Paragraph(text(first) or "–", body),
            Paragraph(str(len(plan[day])), number),
            Paragraph(_pdf_money(day_cost[day]), number),
        ])
    if tickets:
        rows.append([Paragraph("Vé đi lại", body), "", "", "", Paragraph(_pdf_money(tickets), number)])
    rows.append([Paragraph("Tổng", body_bold), "", "",
                 Paragraph(str(count), number_bold), Paragraph(_pdf_money(total), number_bold)])
    story.append(make_table(rows, (.14, .31, .13, .18, .24), total_row))

    # ---------- 2. Lịch trình chi tiết ----------
    story.append(Paragraph("2. Lịch trình chi tiết", section))
    for i, day in enumerate(days, start=1):
        day_head = Paragraph(
            f'<font name="{bold}" size="11">Ngày {i}</font>'
            f'&nbsp;&nbsp;<font color="#5B7075">{weekday(day)}, {show_date(day)}</font>',
            style(f"day{i}", 9.5, spaceBefore=4 if i == 1 else 14, spaceAfter=5, keepWithNext=1))
        story.append(day_head)

        if not plan[day]:
            story.append(Paragraph("Chưa có hoạt động nào.", small))
            continue

        rows = [[Paragraph("Giờ", head), Paragraph("Hoạt động", head), Paragraph("Loại", head),
                 Paragraph("Giá mỗi người", head_right), Paragraph("Cả nhóm", head_right)]]
        for activity in plan[day]:
            when = text(_pdf_start(activity)) or "–"
            if activity.get("end_time"):
                when += f" – {text(activity['end_time'])}"

            detail = [Paragraph(text(activity.get("name")) or "Hoạt động", body_bold)]
            address = activity_address(activity)
            if text(address):
                detail.append(Paragraph(f"Địa chỉ: {text(address)}", small))
            elif text(activity.get("location")):
                detail.append(Paragraph(f"Địa điểm: {text(activity['location'])}", small))
            if text(activity.get("note")):
                detail.append(Paragraph(f"Ghi chú: {text(activity['note'])}", small))

            price = int(activity.get("price_per_person", 0) or 0)
            category = EXPLORE_CATS.get(activity.get("category"))
            rows.append([
                Paragraph(when, body),
                detail,
                Paragraph(f'<font color="{category[3]}">{category[1]}</font>' if category else "Khác", body),
                Paragraph(_pdf_money(price) if price else "–", number),
                Paragraph(_pdf_money(cost(activity)) if price else "–", number),
            ])
        rows.append([Paragraph("Tổng ngày", body_bold), "", "", "",
                     Paragraph(_pdf_money(day_cost[day]), number_bold)])
        story.append(make_table(rows, (.17, .34, .14, .17, .18), total_row))

    if any(not int(a.get("price_per_person", 0) or 0) for items in plan.values() for a in items):
        story.append(Spacer(1, 6))
        story.append(Paragraph("Dấu – ở cột giá: hoạt động miễn phí hoặc chưa nhập giá.", small))

    # ---------- 3. Chi phí ----------
    groups = [(label, sum(cost(a) for items in plan.values() for a in items if a.get("category") == key))
              for key, (_, label, _, _) in EXPLORE_CATS.items()]
    groups.insert(0, ("Vé đi lại", tickets))
    groups.append(("Khác", total - sum(amount for _, amount in groups)))

    rows = [[Paragraph("Khoản", head), Paragraph("Tỉ lệ", head_right),
             Paragraph("Mỗi người", head_right), Paragraph("Cả nhóm", head_right)]]
    for label, amount in groups:
        if amount:
            share = f"{amount / total * 100:.1f}%".replace(".", ",")
            rows.append([Paragraph(label, body), Paragraph(share, number),
                         Paragraph(_pdf_money(amount / members), number),
                         Paragraph(_pdf_money(amount), number)])
    rows.append([Paragraph("Tổng chi phí dự kiến", body_bold),
                 Paragraph("100%" if total else "–", number_bold),
                 Paragraph(_pdf_money(total / members), number_bold),
                 Paragraph(_pdf_money(total), number_bold)])
    cost_part = [Paragraph("3. Chi phí", section), make_table(rows, (.37, .15, .23, .25), total_row)]

    if budget:
        over = remaining < 0
        result = style("result", 10, red if over else teal, bold, 2)
        balance = Table([
            ["", Paragraph("Ngân sách", body), Paragraph(_pdf_money(budget), number)],
            ["", Paragraph("Chi phí dự kiến", body), Paragraph(_pdf_money(total), number)],
            ["", Paragraph("Vượt ngân sách" if over else "Còn lại", body_bold),
             Paragraph(_pdf_money(abs(remaining)), result)],
        ], colWidths=[width * s for s in (.48, .27, .25)])
        balance.setStyle(TableStyle(grid[3:] + [
            ("LINEBELOW", (1, 0), (-1, -1), 0.5, rule),
            ("LINEABOVE", (1, -1), (-1, -1), 1, red if over else teal),
        ]))
        cost_part += [Spacer(1, 12), balance]
    story.append(KeepTogether(cost_part))

    # ---------- 4. Đồ mang đi ----------
    def tick_box(done):
        box = Drawing(10, 10)
        box.add(Rect(.5, .5, 9, 9, fillColor=None, strokeColor=teal, strokeWidth=0.9))
        if done:
            box.add(PolyLine([2.4, 5.2, 4.3, 2.9, 7.8, 7.6], strokeColor=teal, strokeWidth=1.3))
        return box

    for group in dict.fromkeys(item["group"] for item in packing):
        cells = []
        for item in (item for item in packing if item["group"] == group):
            more = "; ".join(part for part in (item["count"], item["why"]) if part)
            cells.append([tick_box(item["done"]), [Paragraph(text(item["name"]) or "–", body)]
                          + ([Paragraph(text(more), small)] if more else [])])
        cells += [["", ""]] * (len(cells) % 2)
        table = Table([cells[k] + cells[k + 1] for k in range(0, len(cells), 2)],
                      colWidths=[width * share for share in (.045, .455, .045, .455)])
        table.setStyle(TableStyle([
            ("VALIGN", (0, 0), (-1, -1), "TOP"), ("LINEBELOW", (0, 0), (-1, -1), 0.5, rule),
            ("LEFTPADDING", (0, 0), (-1, -1), 4), ("RIGHTPADDING", (0, 0), (-1, -1), 4),
            ("TOPPADDING", (0, 0), (-1, -1), 4), ("BOTTOMPADDING", (0, 0), (-1, -1), 5)]))
        part = [Paragraph(group, style("pack_group", 9.5, face=bold, spaceBefore=9, spaceAfter=3, keepWithNext=1)), table]
        if group == packing[0]["group"]:
            part.insert(0, Paragraph("4. Đồ mang đi", section))
        story.append(KeepTogether(part))

    # ---------- Chân trang ----------
    footer_name = f"{trip.get('name', '')} · {trip.get('destination', '')}"
    footer_name = "".join(ch for ch in footer_name if ord(ch) in glyphs)
    while footer_name and pdfmetrics.stringWidth(footer_name, font, 8) > width - 70:
        footer_name = footer_name[:-1]

    def footer(page, document):
        page.saveState()
        page.setStrokeColor(rule)
        page.setLineWidth(0.5)
        page.line(document.leftMargin, 36, A4[0] - document.rightMargin, 36)
        page.setFont(font, 8)
        page.setFillColor(muted)
        page.drawString(document.leftMargin, 24, footer_name)
        page.drawRightString(A4[0] - document.rightMargin, 24, f"Trang {page.getPageNumber()}")
        page.restoreState()

    doc.build(story, onFirstPage=footer, onLaterPages=footer)
    return buffer.getvalue()


# ==================== GỢI Ý LỊCH TRÌNH ====================
PLAN_RADIUS = 60       # chỉ gợi ý những nơi trong khoảng này quanh điểm đến (km, đường chim bay)
PLAN_MEAL_RADIUS = 12  # quán ăn cách chỗ đang chơi hoặc trung tâm không quá (km)
PLAN_FAR_MEAL = 30     # quanh chỗ chơi không có quán thì chịu đi xa hơn, tới mức này (km)
PLAN_MEAL_PRICE = 70_000  # giá ước chừng cho bữa tự chọn
PLAN_PACES = {"Vừa phải": 2, "Thong thả": 1}  # số nơi chơi mỗi buổi

# Những thứ không xếp tự động được: tour dài ngày, lễ hội theo mùa, chợ họp theo phiên...
PLAN_SKIP_UNITS = ("tour", "đêm", "buổi học", "lượt bay", "người, thuê hướng dẫn", "vé tàu cao tốc một chiều")
PLAN_SKIP_WORDS = ("lễ hội|^hội|festival|trekking|chợ phiên|chợ tình|chợ viềng|săn mây|đón bình minh|xem thú đêm"
                   "|câu mực|cột mốc|cửa khẩu|vincom|sân bay|leo sống lưng")
PLAN_EVENING_WORDS = ("chợ đêm|phố đi bộ|múa rối|rối nước|nghe|show|phố tạ hiện|phố tây|phố ẩm thực|thả đèn"
                      "|cầu rồng|cầu tình yêu|cầu đi bộ|quảng trường|landmark|grand world|thị trấn hoàng hôn")
# Chỉ hợp buổi tối, ban ngày không xếp
PLAN_NIGHT_ONLY = "chợ đêm|phố đi bộ|múa rối|rối nước|nghe|show|phố tạ hiện|phố tây|phố ẩm thực|thả đèn"
PLAN_LONG_WORDS = [  # từ khóa -> số phút nên dành ra
    ("vinwonders|vinpearl|sun world|safari|asia park|đại nam|bà nà|cầu vàng|fansipan|cáp treo hòn thơm|yên tử|núi bà đen", 210),
    ("vườn quốc gia|^vịnh|^đảo|cù lao|tràng an|tam cốc|chùa hương|rừng tràm|địa đạo|^núi|^đỉnh|suối khoáng"
     "|công viên nước|tắm bùn|chợ nổi|du thuyền|lặn", 150),
    ("bảo tàng|^thác|^động|^hang|^bãi|^biển|đại nội|hoàng thành|phố cổ|làng|thung lũng|khu du lịch|^đồi", 90),
]
PLAN_SNACK_WORDS = ("cà phê|^kem|^chè|sữa|atisô|bánh tráng nướng|bánh tráng trộn|bột chiên|phá lấu|súp cua|giá bể"
                    "|^khoai|^chuối|thắng dền|coóng phù|bánh coóng phù|yến sào|bánh tam giác mạch|cơm dừa|bánh đúc")
PLAN_BREAKFAST_WORDS = ("^bún|^phở|^bánh mì|^xôi|^cháo|^hủ tiếu|^mì|^miến|^bánh cuốn|^bánh ướt|^bánh canh|^bánh đa"
                        "|^bánh mướt|^bánh căn|^bánh bèo|^cơm tấm|^cơm hến|^cao lầu|^súp lươn|^bánh tằm|^ram bánh mướt"
                        "|^bánh hỏi|^bánh khoái|^bò kho")
PLAN_DINNER_WORDS = "^lẩu|nướng|quay|hải sản|^cua|^tôm|^ghẹ|^gà|^bò|^dê|^vịt|^cá|^lợn|^cừu|^ốc|^mực|đồ nướng|gỏi"
PLAN_NO_MEAL_WORDS = "^rượu|^dế|^đuông|^bò cạp|^chuột|^nem chua|^tré|canh tiết|nậm pịa|lam nhọ|^rêu|^sam|^rau|^măng|^ngọn|^cải|^nộm|^vả|^cà đắng"
# Món phổ biến ở nhiều nơi, xen với đặc sản của tỉnh để các bữa không lặp lại.
# Quán của từng món nằm trong quan_an.json. (thấp, cao: nghìn đồng một người; bữa hợp, hợp nhất đứng trước)
COMMON_DISHES = {
    "Phở bò": (35, 70, "breakfast"), "Phở gà": (35, 65, "breakfast"), "Bún bò Huế": (35, 65, "breakfast"),
    "Bún riêu cua": (30, 55, "breakfast lunch"), "Bún cá": (30, 55, "breakfast lunch"),
    "Bún mắm": (35, 65, "lunch breakfast"), "Bún ốc": (30, 60, "breakfast lunch"),
    "Miến lươn": (40, 70, "breakfast lunch"), "Bánh mì": (15, 35, "breakfast"),
    "Bánh cuốn": (25, 50, "breakfast"), "Bánh canh": (30, 55, "breakfast lunch"),
    "Bánh ướt": (25, 50, "breakfast"), "Bánh bèo": (25, 50, "breakfast"), "Xôi": (15, 35, "breakfast"),
    "Cháo lòng": (30, 50, "breakfast"), "Hủ tiếu": (30, 60, "breakfast"), "Mì Quảng": (30, 60, "breakfast lunch"),
    "Bò kho": (35, 60, "breakfast"), "Bò né": (45, 80, "breakfast"), "Mì vằn thắn": (35, 60, "breakfast lunch"),
    "Cơm tấm": (35, 65, "lunch breakfast"), "Bún chả": (35, 65, "lunch"), "Bún đậu mắm tôm": (40, 80, "lunch"),
    "Bún thịt nướng": (30, 55, "lunch"), "Cơm gà": (40, 70, "lunch dinner"), "Cơm niêu": (70, 150, "dinner lunch"),
    "Cơm bình dân": (35, 60, "lunch"), "Bánh xèo": (35, 80, "lunch dinner"), "Nem nướng": (45, 90, "lunch dinner"),
    "Bánh tráng cuốn thịt heo": (60, 120, "lunch dinner"), "Cháo vịt": (50, 120, "dinner lunch"),
    "Vịt quay": (70, 150, "dinner"), "Lẩu bò": (100, 200, "dinner"), "Lẩu gà": (100, 200, "dinner"),
    "Lẩu dê": (120, 250, "dinner"), "Lẩu cá": (100, 200, "dinner"), "Lẩu hải sản": (120, 250, "dinner"),
    "Lẩu cua đồng": (100, 200, "dinner"), "Lẩu nấm": (120, 250, "dinner"), "Gà nướng": (90, 180, "dinner lunch"),
    "Bò nướng": (100, 220, "dinner"), "Đồ nướng": (120, 250, "dinner"), "Hải sản": (150, 300, "dinner lunch"),
    "Ốc": (60, 150, "dinner"), "Cá nướng": (90, 180, "dinner lunch"), "Chè": (15, 35, "snack"),
    "Đặc sản địa phương": (100, 200, "dinner lunch"), "Quán ăn địa phương": (60, 140, "lunch dinner breakfast"),
    "Kem": (15, 45, "snack"), "Sữa chua": (15, 35, "snack"), "Bánh tráng nướng": (20, 45, "snack"),
    "Cà phê": (20, 55, "snack"),
}
# Hai mục này là tên chung, mỗi quán một món khác nhau nên được gợi ý lại ở quán khác
PLAN_GENERAL_FOODS = ("Đặc sản địa phương", "Quán ăn địa phương")
# Nơi chưa có quán nào trong dữ liệu thì gợi ý tên món dễ gặp ở khắp nơi
EASY_DISHES = {
    "breakfast": ["Phở bò", "Bánh mì", "Xôi", "Bún bò Huế", "Phở gà", "Bánh cuốn"],
    "lunch": ["Cơm bình dân", "Cơm gà", "Bún chả", "Cơm tấm"],
    "dinner": ["Lẩu gà", "Gà nướng", "Cơm niêu", "Lẩu bò", "Đồ nướng"],
}
EATERY_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "quan_an.json")
PLAN_MEALS = {"breakfast": "Ăn sáng", "lunch": "Ăn trưa", "dinner": "Ăn tối"}


def _has_any(name, words):
    text = " " + re.sub(r"[^\w]+", " ", unicodedata.normalize("NFC", name).lower()).strip() + " "
    return any(_has_word(text, word) for word in words.split("|"))


def _clock(minutes):
    return f"{minutes // 60:02d}:{minutes % 60:02d}"


def common_foods(center):
    """Món phổ biến có quán quanh điểm đến, món nào nhiều quán thì xếp trước."""
    try:
        with open(EATERY_FILE, "r", encoding="utf-8") as f:
            eateries = json.load(f)
    except (OSError, ValueError):
        return []
    foods = []
    for name, (low, high, meals) in COMMON_DISHES.items():
        shops, popular = [], 0
        for title, address, lat, lon, count, *mark in eateries.get(name, []):
            km = distance_km(center, (lat, lon))
            if km <= PLAN_RADIUS and _island(center) == _island((lat, lon)):
                # mark: 1 là quán được các trang du lịch giới thiệu, 2 là thêm vị trí chỉ ước chừng
                shops.append({"n": title, "a": address, "p": [lat, lon], "t": bool(mark), "k": mark == [2]})
                popular = max(popular, count) if km <= PLAN_MEAL_RADIUS else popular
        if shops:
            foods.append({"name": name, "location": shops[0]["a"].split(", ")[-1], "category": "food",
                          "shops": shops, "price": round((low + high) / 2 / 5) * 5000, "unit": "người",
                          "rank": -popular, "meals": tuple(meals.split()), "minutes": 60})
    foods.sort(key=lambda food: food["rank"])
    for index, food in enumerate(foods):
        food["rank"] = 30 if food["name"] == "Quán ăn địa phương" else 6 + index * .5
    return foods


@st.cache_data(show_spinner=False)
def plan_candidates(center, modified):
    """Các nơi chơi và món ăn quanh điểm đến có thể đưa vào lịch.

    rank: thứ tự trong danh sách của tỉnh (nơi nổi tiếng nằm trước), cộng thêm khi ở xa.
    """
    places = _read_positions(modified)

    def find(name, province):
        return places.get(_norm(f"{name}|{province}")) or places.get(_norm(name)) or {}

    # Tỉnh chính là tỉnh có nơi chơi gần điểm đến nhất; nơi của tỉnh bên cạnh xếp sau
    home = min((distance_km(center, find(name, province)["p"]), province)
               for province, info in DESTINATIONS.items() for name in info["attractions"]
               if "p" in find(name, province))[1]
    sights, foods = [], []
    for province, info in DESTINATIONS.items():
        # Tỉnh nhỏ gọn thì món chưa có địa chỉ quán vẫn gợi ý được; tỉnh rộng thì dễ sai vùng
        compact = province == home and all(
            distance_km(center, WEATHER_TOWNS[town]) <= PLAN_RADIUS
            for town in [province, *info["aka"]] if town in WEATHER_TOWNS)
        for category in ("attractions", "entertainment"):
            for index, name in enumerate(info[category]):
                spot = find(name, province)
                price = suggest_price(name, category)
                if "p" not in spot or not price or _has_any(name, PLAN_SKIP_WORDS):
                    continue
                if price[2].startswith(PLAN_SKIP_UNITS):
                    continue
                point = tuple(spot["p"])
                km = distance_km(center, point)
                boat = (_island(center) != _island(point) or price[2].startswith("vé tàu")
                        or "chưa gồm tàu" in price[2])
                if km > (20 if boat else PLAN_RADIUS):
                    continue
                sights.append({
                    "name": name, "location": province, "category": category, "point": point,
                    "price": price_middle(price), "unit": price[2], "boat": boat,
                    "rank": (index + km * .4 + price_middle(price) / 100_000
                             + (4 if category == "entertainment" else 0)
                             + (8 if province != home else 0) - (6 if name.startswith("Vịnh ") else 0)),
                    "minutes": 240 if boat else next(
                        (m for words, m in PLAN_LONG_WORDS if _has_any(name, words)), 60),
                    "evening": _has_any(name, PLAN_EVENING_WORDS),
                    "night_only": _has_any(name, PLAN_NIGHT_ONLY),
                })
        for index, name in enumerate(info["food"]):
            spot = find(name, province)
            price = suggest_price(name, "food")
            if not price or "mua về" in price[2] or price[2] in ("kg", "gói") or _has_any(name, PLAN_NO_MEAL_WORDS):
                continue
            shops = [shop for shop in spot.get("e", []) if distance_km(center, shop["p"]) <= PLAN_RADIUS
                     and _island(center) == _island(shop["p"])]
            if not shops:
                near = find_town(spot["r"]) if spot.get("r") else None
                if spot.get("e") or province != home or not (distance_km(center, near[1]) <= 25 if near else
                                         compact and not spot.get("r")):
                    continue
            middle = price_middle(price)
            if _has_any(name, PLAN_SNACK_WORDS):
                meals = ("snack",)
            elif _has_any(name, PLAN_BREAKFAST_WORDS) and middle <= 100_000:
                meals = ("breakfast", "lunch")
            elif _has_any(name, PLAN_DINNER_WORDS) or price[2].startswith("người"):
                meals = ("dinner", "lunch")
            elif name.startswith("Bánh") and not name.startswith(("Bánh xèo", "Bánh tráng")):
                meals = ("lunch",)
            else:
                meals = ("lunch", "dinner")
            foods.append({"name": name, "location": province, "category": "food", "shops": shops,
                          "price": middle, "unit": price[2], "rank": index, "meals": meals, "minutes": 60})
    # Bỏ món phổ biến đã có trong đặc sản của vùng ("Cơm gà" khi đã có "Cơm gà Hội An")
    local = [f" {food['name'].lower()} " for food in foods if food["shops"]]
    foods += [food for food in common_foods(center)
              if not any(f" {food['name'].lower()} " in name for name in local)]
    return sights, foods


def _closed(sight, day):
    """Những nơi thường đóng cửa cố định theo thứ trong tuần."""
    weekday = date.fromisoformat(day).weekday()
    if sight["name"].startswith("Lăng Chủ tịch"):
        return weekday in (0, 4)
    return weekday == 0 and _has_any(sight["name"], "bảo tàng|nhà cổ|hoàng thành")


def _plan_minutes(before, after):
    """Số phút đi lại; đi tàu ra đảo thì tính chừng 45 phút."""
    if not before or not after:
        return 0
    return estimate_travel(before, after)[1] or 45


def plan_activity(choice, start, end, shop=None):
    """Tạo hoạt động từ một nơi được chọn, cùng dạng với hoạt động thêm ở trang Khám phá."""
    note = ""
    if choice["category"] == "food" and not shop and choice["location"]:
        note = "Chưa có địa chỉ quán, bạn tìm quán gần chỗ đang chơi."
    elif choice.get("boat"):
        note = "Phải đi tàu, nên đặt vé trước."
    elif "chưa gồm" in choice["unit"]:
        note = f"Giá {choice['unit']}."
    elif choice["name"].startswith("Chợ nổi"):
        note = "Chợ đông nhất lúc sáng sớm, khoảng 5 đến 7 giờ."
    activity = {
        "id": str(uuid.uuid4()), "start_time": _clock(start), "end_time": _clock(end),
        "name": choice["name"], "location": choice["location"], "note": note,
        "category": choice["category"], "price_per_person": int(choice["price"]), "suggested": True,
    }
    if shop:
        set_shop(activity, shop)
        if shop.get("t"):
            activity["note"] = "Quán được các trang du lịch giới thiệu."
        if choice["name"] == "Quán ăn địa phương" and start < 10 * 60:
            activity["note"] = "Nên hỏi trước quán có bán buổi sáng không."
    return activity


def _free_start(start, minutes, latest_end, busy):
    """Giờ bắt đầu sớm nhất không trùng hoạt động đã có, None nếu không còn chỗ."""
    start = -(-start // 15) * 15
    while start + minutes <= latest_end:
        if not has_conflict(busy, _clock(start), _clock(start + minutes)):
            return start
        start += 15
    return None


def make_plan(center, days, kept, limit, per_half, first_start, last_end, trip_days, used=(), seed=0):
    """Xếp lịch cho từng ngày: {ngày: [hoạt động]}.

    kept: hoạt động đã có của từng ngày, được giữ nguyên và né giờ.
    limit: số tiền tối đa cho một người (None là không giới hạn).
    """
    modified = os.path.getmtime(POSITION_FILE) if os.path.exists(POSITION_FILE) else 0
    sights, foods = plan_candidates(center, modified)
    home = min(sights, key=lambda s: distance_km(center, s["point"]))["location"] if sights else ""
    shuffle = random.Random(seed)
    jitter = {item["name"]: shuffle.uniform(0, 22) if seed else 0 for item in sights + foods}
    last_kind = {}  # chữ đầu của món ở bữa cùng loại hôm trước: "phở", "bún", "lẩu"...
    used_names, used_shops, used_points = set(used), set(), []
    times = {}  # số lần mỗi món đã có trong lịch
    had_boat = False
    left = limit
    plan = {}

    for number, day in enumerate(days):
        busy = list(kept.get(day, []))
        plan[day] = result = []
        clock = first_start if day == trip_days[0] else 7 * 60 + 30
        day_end = last_end if day == trip_days[-1] else 21 * 60 + 30
        money = None if left is None else left / (len(days) - number)
        where = center
        spent = 0

        def affordable(price, reserve=0):
            return money is None or price == 0 or spent + price + reserve <= money

        def add(choice, start, shop=None, minutes=None):
            nonlocal clock, where, spent
            end = start + (minutes or choice["minutes"])
            activity = plan_activity(choice, start, end, shop)
            result.append(activity)
            busy.append(activity)
            clock, spent = end, spent + choice["price"]
            where = tuple(shop["p"]) if shop else choice.get("point", where)
            if choice["location"]:
                used_names.add(choice["name"])
            if shop:
                used_shops.add(shop["n"])
                times[choice["name"]] = times.get(choice["name"], 0) + 1

        def meal(kind, earliest, latest, minutes):
            """latest: giờ muộn nhất còn hợp để bắt đầu bữa này."""
            here = where
            options = []
            eaten = {a["name"] for a in busy if a["name"] not in PLAN_GENERAL_FOODS}
            eaten_at = {a.get("venue") for a in busy}
            today = [a["name"].split()[0] for a in result if a["category"] == "food"]
            for food in foods:
                if kind not in food["meals"] or food["name"] in eaten or not affordable(food["price"]):
                    continue
                # Ăn lại món cũ thì phải sang quán khác, và chỉ khi hết món mới
                general = food["name"] in PLAN_GENERAL_FOODS
                again = (6 if general else 60 * max(1, times.get(food["name"], 0))) if food["name"] in used_names else 0
                first_word = food["name"].split()[0]
                again += 8 * (first_word in today) + 6 * (first_word == last_kind.get(kind))
                near = [shop for shop in food["shops"] if distance_km(here, shop["p"]) <= PLAN_MEAL_RADIUS
                        or (kind == "dinner" and distance_km(center, shop["p"]) <= PLAN_MEAL_RADIUS)]
                shops = [shop for shop in near if shop["n"] not in used_shops]
                if not shops and near and not any(shop["n"] in eaten_at for shop in near):
                    # Nơi ít quán: hết quán mới thì quay lại quán đã ăn hôm trước
                    shops, again = near, again + 500
                if not shops:
                    far = [shop for shop in food["shops"] if distance_km(here, shop["p"]) <= PLAN_FAR_MEAL
                           and _island(here) == _island(shop["p"])]
                    if far:
                        shop = min(far, key=lambda s: distance_km(here, s["p"]))
                        travel = _plan_minutes(here, tuple(shop["p"]))
                        if _free_start(max(clock + travel, earliest), minutes,
                                       min(latest + minutes, day_end), busy) is not None:
                            options.append((2000 + distance_km(here, shop["p"]) * 10 + again,
                                            food["name"], food, shop))
                    if not food["shops"] and again < 60:
                        # Món chưa có địa chỉ quán chỉ dùng khi không còn quán nào gần đây
                        options.append((5000 + food["rank"] + again, food["name"], food, None))
                    continue
                # Quán được giới thiệu thì đi xa thêm 3 km vẫn đáng
                shop = min(shops, key=lambda s: distance_km(here, s["p"]) - 3 * bool(s.get("t")))
                score = (food["rank"] + food["meals"].index(kind) * 6 + distance_km(here, shop["p"]) * 2
                         + jitter[food["name"]] + again - 5 * bool(shop.get("t")))
                # Bữa sáng thì tiệm bán đồ sáng luôn đứng trước quán ăn nói chung
                score += 300 * (kind == "breakfast" and food["name"] == "Quán ăn địa phương")
                options.append((score, food["name"], food, shop))
            food, shop = min(options, key=lambda option: option[:2])[2:] if options else (None, None)
            if not options:
                # Quanh đây không có quán nào: gợi ý món dễ tìm, hết nữa mới để tự chọn
                easy = [name for name in EASY_DISHES[kind] if name not in used_names and name not in eaten
                        and affordable(sum(COMMON_DISHES[name][:2]) * 500)]
                if easy:
                    low, high, _ = COMMON_DISHES[easy[0]]
                    food, shop = {"name": easy[0], "location": home, "category": "food", "unit": "",
                                  "price": round((low + high) / 2 / 5) * 5000}, None
                elif not food:
                    food = {"name": f"{PLAN_MEALS[kind]} tự chọn", "location": "", "category": "food",
                            "unit": "", "price": PLAN_MEAL_PRICE if affordable(PLAN_MEAL_PRICE) else 40_000}
            near_by = shop and distance_km(where, shop["p"]) <= PLAN_MEAL_RADIUS
            travel = _plan_minutes(where, tuple(shop["p"])) if shop and not (kind == "breakfast" and near_by) else 0
            start = _free_start(max(clock + travel, earliest), minutes, min(latest + minutes, day_end), busy)
            if start is not None:
                add(food, start, shop, minutes)
                last_kind[kind] = food["name"].split()[0]

        def visit(latest_end, reserve, evening=False, morning=False):
            nonlocal had_boat
            options = []
            for sight in sights:
                if (sight["name"] in used_names or sight["evening" if evening else "night_only"] != evening
                        or _closed(sight, day) or not affordable(sight["price"], reserve)):
                    continue
                if any(distance_km(sight["point"], point) < .03 for point in used_points):
                    continue  # hai tên của cùng một chỗ
                if sight["boat"] and (had_boat or evening or not morning or where_sights):
                    continue
                if not morning and _has_any(sight["name"], "lăng chủ tịch|chợ nổi"):
                    continue
                km = distance_km(where, sight["point"])
                if km > (8 if evening else 40 if where_sights else PLAN_RADIUS):
                    continue
                minutes = 75 if evening else sight["minutes"]
                # Đi tàu mất cả buổi sáng, cho phép về muộn hơn một chút
                start = _free_start(clock + _plan_minutes(where, sight["point"]), minutes,
                                    min(latest_end + 45, day_end) if sight["boat"] else latest_end, busy)
                if start is None:
                    continue
                # Nơi đầu tiên trong ngày chọn theo độ nổi tiếng, các nơi sau ưu tiên gần
                score = sight["rank"] + jitter[sight["name"]] + (km * 1.5 if where_sights else 0)
                options.append((score, sight["name"], sight, start, minutes))
            if not options:
                return False
            sight, start, minutes = min(options)[2:]
            add(sight, start, minutes=minutes)
            used_points.append(sight["point"])
            where_sights.append(sight["name"])
            had_boat = had_boat or sight["boat"]
            return True

        where_sights = []
        if clock <= 9 * 60:
            meal("breakfast", clock, 9 * 60, 45)
        for _ in range(per_half):
            if clock < 11 * 60:
                visit(min(12 * 60 + 45, day_end), 2 * PLAN_MEAL_PRICE, morning=True)
        if clock <= 13 * 60 + 30:
            meal("lunch", 11 * 60 + 15, 13 * 60 + 30, 60)
        for _ in range(per_half):
            if clock < 17 * 60:
                clock = max(clock, 13 * 60 + 30)
                visit(min(18 * 60, day_end), PLAN_MEAL_PRICE)
        meal("dinner", 18 * 60, 20 * 60, 75)
        if clock <= 20 * 60 + 30 and clock >= 18 * 60:
            if not visit(min(21 * 60 + 45, day_end), 0, evening=True):
                snacks = []
                for food in foods:
                    if not food["shops"]:
                        continue
                    shop = min(food["shops"], key=lambda s: distance_km(where, s["p"]))
                    km = distance_km(where, shop["p"])
                    if ("snack" in food["meals"] and food["name"] not in used_names and km <= 5
                            and affordable(food["price"])):
                        snacks.append((food["rank"] + km * 2 + jitter[food["name"]], food["name"], food, shop))
                if snacks:
                    food, shop = min(snacks)[2:]
                    start = _free_start(clock + _plan_minutes(where, tuple(shop["p"])), 45, day_end, busy)
                    if start is not None:
                        add(food, start, shop, 45)
        if left is not None:
            left = max(0, left - spent)
    return plan


def plan_towns():
    """Danh sách nơi để chọn, mỗi vị trí chỉ lấy một tên."""
    by_point = {point: name for name, point in WEATHER_TOWNS.items()}
    return {name: point for point, name in sorted(by_point.items(), key=lambda item: _norm(item[1]))}


def plan_cost(activities):
    return sum(int(a.get("price_per_person", 0) or 0) for a in activities)


def _plan_key(day, activity):
    return f"{day}_{activity['id']}"


def remove_from_plan(trip_id, day, activity_id):
    items = st.session_state.plans[trip_id]["days"][day]
    items[:] = [a for a in items if a["id"] != activity_id]


def discard_plan(trip_id):
    st.session_state.get("plans", {}).pop(trip_id, None)


def save_plan(data, trip, days):
    """Chép lịch gợi ý vào chuyến đi, rồi mở trang tự thêm để xem lịch đầy đủ."""
    draft = st.session_state.plans[trip["id"]]
    fresh = {}
    for day in days:
        if day not in draft["days"]:
            continue
        fresh[day] = [a for a in trip["schedule"].get(day, []) if a.get("id") not in draft["replaces"]]
        for activity in sorted(draft["days"][day], key=_pdf_minutes):
            if has_conflict(fresh[day], activity["start_time"], activity["end_time"]):
                st.session_state.plan_error = (
                    f"Chưa lưu được: {activity['name']} ({activity['start_time']}, "
                    f"{datetime.strptime(day, '%Y-%m-%d'):%d/%m}) trùng giờ với hoạt động khác. "
                    "Hãy sửa giờ hoặc bỏ bớt.")
                return
            fresh[day].append(activity)
    members = int(trip.get("members", 1) or 1)
    for day, activities in fresh.items():
        for activity in activities:
            if activity.get("suggested"):
                activity["total_cost"] = int(activity["price_per_person"]) * members
        trip["schedule"][day] = activities
    save_data(data)
    discard_plan(trip["id"])
    st.session_state.schedule_mode = SCHEDULE_MODES[0]
    st.session_state.plan_saved = "✅ Đã lưu vào lịch trình. Xem ở mục Lịch trình chi tiết bên dưới."


def edit_saved_plan(trip, days):
    """Mở lại các hoạt động đã lưu từ phần gợi ý để sửa."""
    saved = {day: [dict(a) for a in trip["schedule"].get(day, []) if a.get("suggested")] for day in days}
    saved = {day: items for day, items in saved.items() if items}
    st.session_state.setdefault("plans", {})[trip["id"]] = {
        "days": saved, "replaces": {a["id"] for items in saved.values() for a in items},
        "center": None, "limit": None}


def _plan_swaps(candidates, activity, here, taken):
    """Những nơi có thể đổi sang, gần nhất xếp trước."""
    sights, foods = candidates
    if activity.get("category") == "food":
        hour = _pdf_minutes(activity)
        kinds = ("breakfast",) if hour < 10 * 60 else ("lunch", "dinner", "breakfast") if hour < 16 * 60 \
            else ("dinner", "lunch", "snack")
        found = []
        for food in foods:
            if food["name"] in taken or not set(kinds) & set(food["meals"]):
                continue
            if not food["shops"]:
                continue
            shop = min(food["shops"], key=lambda s: distance_km(here, s["p"]))
            found.append((distance_km(here, shop["p"]), food["name"], food, shop))
    else:
        found = [(distance_km(here, s["point"]), s["name"], s, None) for s in sights if s["name"] not in taken]
    return [(km, item, shop) for km, _, item, shop in sorted(found, key=lambda f: f[:2])[:40]]


def edit_plan_item(trip_id, day, activity, candidates, here, taken):
    """Khung sửa một hoạt động trong lịch gợi ý."""
    key = _plan_key(day, activity)
    swaps = _plan_swaps(candidates, activity, here, taken) if here else []
    pick = st.selectbox(
        "Đổi sang nơi khác", [None] + list(range(len(swaps))), key=f"plan_swap_{key}",
        format_func=lambda i: f"Giữ {activity['name']}" if i is None else
        f"{swaps[i][1]['name']} (cách {km_text(swaps[i][0])})")
    c1, c2 = st.columns(2)
    with c1:
        start = st.time_input("Bắt đầu", datetime.strptime(activity["start_time"], "%H:%M").time(),
                              key=f"plan_start_{key}")
    with c2:
        end = st.time_input("Kết thúc", datetime.strptime(activity["end_time"], "%H:%M").time(),
                            key=f"plan_end_{key}")
    # Đổi nơi thì ô giá lấy giá gợi ý của nơi mới
    name = activity["name"] if pick is None else swaps[pick][1]["name"]
    price = st.number_input(
        "Chi phí cho một người (VNĐ)", min_value=0, step=5000,
        value=int(activity["price_per_person"] if pick is None else swaps[pick][1]["price"]),
        key=f"plan_price_{key}_{name}")
    if st.button("Xong", key=f"plan_apply_{key}", type="primary", use_container_width=True):
        items = st.session_state.plans[trip_id]["days"][day]
        s, e = start.strftime("%H:%M"), end.strftime("%H:%M")
        if s >= e:
            st.error("Giờ kết thúc phải sau giờ bắt đầu!")
        elif has_conflict(items, s, e, exclude_id=activity["id"]):
            st.error("Trùng thời gian với hoạt động khác!")
        else:
            changed = activity
            if pick is not None:
                _, choice, shop = swaps[pick]
                changed = plan_activity(choice, 0, 0, shop)
            changed.update(start_time=s, end_time=e, price_per_person=int(price))
            items[items.index(activity)] = changed
            st.rerun()


def show_plan(data, trip, days):
    """Hiện lịch gợi ý để xem, đổi, bỏ rồi lưu."""
    draft = st.session_state.plans[trip["id"]]
    planned = [day for day in days if day in draft["days"]]
    members = int(trip.get("members", 1) or 1)
    total = sum(plan_cost(draft["days"][day]) for day in planned) * members
    count = sum(len(draft["days"][day]) for day in planned)

    section_title("Lịch gợi ý")
    boxes = [("Số ngày", len(planned)), ("Hoạt động", count),
             (f"Chi phí cho {members} người", f"{total:,.0f} đ")]
    if draft["limit"]:
        boxes.append(("Tiền dự định", f"{draft['limit']:,.0f} đ"))
    stats_strip(boxes)
    if draft["limit"] and total > draft["limit"]:
        st.warning(f"Lịch này vượt số tiền dự định {total - draft['limit']:,.0f} đ. "
                   "Bạn có thể đổi hoặc bỏ bớt vài nơi.")
    st.caption("Chi phí gồm ăn uống và vé, chưa gồm phòng nghỉ và đi lại. Giá và giờ mở cửa có thể đã đổi, "
               "nên hỏi lại trước khi đi. Quán ăn lấy từ các trang du lịch và dữ liệu mở Overture Maps, chưa kiểm tra từng quán.")
    if draft.get("few"):
        st.info("Ứng dụng có ít nơi chơi quanh đây nên lịch còn nhiều giờ trống. "
                "Bạn có thể lưu lịch này rồi thêm nơi khác ở phần Tự thêm hoạt động.")
    if "plan_error" in st.session_state:
        st.error(st.session_state.pop("plan_error"))

    points = [activity_position(a) for items in draft["days"].values() for a in items]
    center = draft["center"] or next((point for point in points if point), None)
    modified = os.path.getmtime(POSITION_FILE) if os.path.exists(POSITION_FILE) else 0
    candidates = plan_candidates(tuple(center), modified) if center else ([], [])
    taken = {a["name"] for items in draft["days"].values() for a in items}
    taken |= {a.get("name") for items in trip["schedule"].values() for a in items}
    for day in planned:
        items = draft["days"][day]
        kept = [a for a in trip["schedule"].get(day, []) if a.get("id") not in draft["replaces"]]
        ordered = sorted(items + kept, key=_pdf_minutes)
        with st.expander(f"Ngày {days.index(day) + 1}, {datetime.strptime(day, '%Y-%m-%d'):%d/%m/%Y} "
                         f"({plan_cost(ordered) * members:,.0f} đ)", expanded=True):
            if not ordered:
                st.info("Không còn hoạt động nào trong ngày này.")
            here = center
            for i, activity in enumerate(ordered):
                mine = any(activity is a for a in items)
                last = i == len(ordered) - 1
                emoji, _, bg, _ = EXPLORE_CATS.get(activity.get("category", ""), ("📍", "", "#DDEFEA", ""))
                place = activity_address(activity) or str(activity.get("location", ""))
                place = html.escape(place) + " " + _map_link(
                    "Xem bản đồ", activity.get("venue") or activity["name"],
                    activity.get("address") or str(activity.get("location", ""))) if place else "Quán gần chỗ chơi"
                price = plan_cost([activity])
                price = f"{price:,.0f} đ một người" if price else "Miễn phí hoặc chưa rõ giá"
                note = "" if mine else "Đã có sẵn trong lịch của bạn"
                note = note or str(activity.get("note", ""))
                note = f'<div class="activity-note">{html.escape(note)}</div>' if note else ""
                left_col, right_col = st.columns([4, 1])
                with left_col:
                    show_html(f"""
                    <div class="stop{' last' if last else ''}">
                        <div class="when">{html.escape(_pdf_start(activity))}<small>{html.escape(str(activity.get('end_time', '')))}</small></div>
                        <div class="pin" style="background:{bg}">{emoji}</div>
                        <div class="what">
                            <div class="activity-name">{html.escape(str(activity.get('name', '')))}</div>
                            <div class="activity-info">{place}</div>
                            <div class="activity-info">{price}</div>
                            {note}
                            {travel_html(activity, ordered[i + 1]) if not last else ""}
                        </div>
                    </div>
                    """)
                here = activity_position(activity) or here
                if mine:
                    with right_col:
                        with st.popover("✏️ Sửa", use_container_width=True):
                            edit_plan_item(trip["id"], day, activity, candidates, here, taken)
                        st.button("🗑️ Bỏ", key=f"plan_drop_{_plan_key(day, activity)}",
                                  use_container_width=True, on_click=remove_from_plan,
                                  args=(trip["id"], day, activity["id"]))

    c1, c2 = st.columns([2, 1])
    with c1:
        st.button("💾 Lưu vào lịch trình", type="primary", use_container_width=True, key="plan_save",
                  on_click=save_plan, args=(data, trip, days))
    with c2:
        st.button("Hủy", use_container_width=True, key="plan_cancel",
                  on_click=discard_plan, args=(trip["id"],))


def page_suggest(data, trip, days):
    """Phần gợi ý sẵn lịch trình trong trang Lập lịch trình."""
    trip_id = trip["id"]
    members = int(trip.get("members", 1) or 1)
    section_title("Gợi ý sẵn lịch trình")

    if any(a.get("suggested") for day in days for a in trip["schedule"][day]) \
            and trip_id not in st.session_state.get("plans", {}):
        st.button("✏️ Sửa lịch gợi ý đã lưu", key="plan_edit_saved", on_click=edit_saved_plan, args=(trip, days))

    towns = plan_towns()
    found = find_town(trip.get("destination", ""))
    if found:
        same = next((name for name, point in towns.items() if point == found[1]), None)
        if not same:
            towns = {found[0]: found[1], **towns}
        found = same or found[0]
    names = list(towns)
    planned = trip_planned_cost(trip)
    budget = float(trip.get("budget", 0) or 0)
    empty_days = [day for day in days if not trip["schedule"][day]]

    with st.container(border=True):
        c1, c2 = st.columns(2)
        with c1:
            town = st.selectbox("📍 Đi chơi ở đâu", names, index=names.index(found) if found else None,
                                placeholder="Chọn nơi đến", key=f"plan_town_{trip_id}")
        with c2:
            pace = st.selectbox("🚶 Đi kiểu nào", list(PLAN_PACES), key=f"plan_pace_{trip_id}",
                                help="Vừa phải: khoảng 2 nơi mỗi buổi. Thong thả: 1 nơi mỗi buổi.")
        chosen = st.multiselect(
            "📅 Ngày cần gợi ý", days, default=empty_days or days, key=f"plan_days_{trip_id}_{len(days)}_{days[0]}",
            format_func=lambda d: f"Ngày {days.index(d) + 1}, {datetime.strptime(d, '%Y-%m-%d'):%d/%m}",
            help="Đi nhiều nơi thì gợi ý từng nơi một: chọn nơi đến và những ngày ở đó. "
                 "Hoạt động bạn đã thêm vẫn được giữ.")
        c1, c2, c3 = st.columns(3)
        with c1:
            limit = st.number_input(
                f"💵 Tiền ăn và chơi cho {members} người", min_value=0, step=100_000,
                value=int(max(0, budget - planned) / 2 // 100_000 * 100_000), key=f"plan_limit_{trip_id}",
                help="Đã điền một nửa ngân sách còn lại, nửa kia để dành cho phòng nghỉ và đi lại. "
                     "Để 0 nếu không giới hạn.")
        with c2:
            first = st.time_input("Ngày đầu bắt đầu lúc", datetime.strptime("07:30", "%H:%M").time(),
                                  key=f"plan_first_{trip_id}")
        with c3:
            final = st.time_input("Ngày cuối kết thúc lúc", datetime.strptime("21:30", "%H:%M").time(),
                                  key=f"plan_final_{trip_id}")
        has_plan = trip_id in st.session_state.get("plans", {})
        if st.button("🔄 Gợi ý cách khác" if has_plan else "✨ Gợi ý lịch trình", type="primary",
                     use_container_width=True, key="plan_make"):
            if not town:
                st.warning("Hãy chọn nơi đến trước.")
            elif not chosen:
                st.warning("Hãy chọn ít nhất một ngày.")
            else:
                chosen = sorted(chosen)
                turn = st.session_state.get("plan_turn", -1) + 1 if has_plan else 0
                st.session_state.plan_turn = turn
                used = {a.get("name") for items in trip["schedule"].values() for a in items}
                made = make_plan(
                    towns[town], chosen, trip["schedule"], limit / members if limit else None,
                    PLAN_PACES[pace], first.hour * 60 + first.minute, final.hour * 60 + final.minute,
                    days, used, turn)
                visits = sum(a["category"] != "food" for items in made.values() for a in items)
                if visits:
                    st.session_state.setdefault("plans", {})[trip_id] = {
                        "days": made, "replaces": set(), "center": towns[town], "limit": limit,
                        "few": visits < len(chosen) * PLAN_PACES[pace]}
                    st.rerun()
                else:
                    st.warning("Chưa xếp được: ứng dụng có quá ít nơi chơi quanh đây, hoặc những ngày đã chọn "
                               "không còn giờ trống. Bạn thử nơi khác, ngày khác, hoặc dùng phần Tự thêm hoạt động.")

    if trip_id in st.session_state.get("plans", {}):
        show_plan(data, trip, days)
    else:
        st.info("Bấm nút trên, ứng dụng sẽ xếp sẵn chỗ chơi, chỗ ăn và giờ giấc cho từng ngày. "
                "Bạn xem, đổi hoặc bỏ chỗ nào không thích rồi mới lưu.")


# ==================== VÉ TỪ CHỖ BẠN ====================
# Vé máy bay: giờ bay, giá và chỗ bán lấy từ Google Flights qua dịch vụ SerpApi, cần khóa SERPAPI_KEY
# trong Secrets (không ghi khóa vào tệp này). Không có khóa hoặc lỗi thì chỉ mở trang tìm vé, không đoán số.
# Vé xe: Vexere không cho ứng dụng ngoài đọc số ghế, nên chỉ mở đúng trang của tuyến để xem trực tiếp.
FLIGHT_URL = "https://serpapi.com/search.json"
FLIGHT_SEARCHES = 20   # số lần tra vé trong một lượt mở trang, vì gói miễn phí có hạn mức mỗi tháng

# Sân bay có chuyến bay thường lệ. Long Thành chưa có vì đã lùi ngày khai thác (tin tháng 12/2026).
AIRPORTS = {
    "HAN": ("Nội Bài", 21.221, 105.807), "HPH": ("Cát Bi", 20.819, 106.725), "VDO": ("Vân Đồn", 21.118, 107.414),
    "DIN": ("Điện Biên", 21.397, 103.008), "THD": ("Thọ Xuân", 19.902, 105.468), "VII": ("Vinh", 18.738, 105.671),
    "VDH": ("Đồng Hới", 17.515, 106.591), "HUI": ("Phú Bài", 16.402, 107.703), "DAD": ("Đà Nẵng", 16.044, 108.199),
    "VCL": ("Chu Lai", 15.403, 108.706), "PXU": ("Pleiku", 14.005, 108.017), "UIH": ("Phù Cát", 13.955, 109.042),
    "TBB": ("Tuy Hòa", 13.050, 109.334), "CXR": ("Cam Ranh", 11.998, 109.219), "BMV": ("Buôn Ma Thuột", 12.668, 108.120),
    "DLI": ("Liên Khương", 11.750, 108.367), "SGN": ("Tân Sơn Nhất", 10.819, 106.652), "VCA": ("Cần Thơ", 10.085, 105.712),
    "PQC": ("Phú Quốc", 10.170, 103.993), "VCS": ("Côn Đảo", 8.732, 106.633), "VKG": ("Rạch Giá", 9.958, 105.132),
    "CAH": ("Cà Mau", 9.178, 105.178),
}
# Trang bán vé chính thức của hãng, dò theo tên hãng mà Google Flights trả về
AIRLINE_SITES = {
    "vietnam airlines": "https://www.vietnamairlines.com/", "vietjet": "https://www.vietjetair.com/",
    "bamboo": "https://www.bambooairways.com/", "vietravel": "https://www.vietravelairlines.com/",
}
BIG_AIRPORTS = ("HAN", "DAD", "SGN")

# Tỉnh trên Vexere (theo 63 tỉnh cũ): mã, tên trong đường link, các nơi thuộc tỉnh đó
BUS_PROVINCES = {
    1: ("an-giang", "An Giang, Long Xuyên, Châu Đốc, Tịnh Biên"), 2: ("ba-ria-vung-tau", "Bà Rịa, Vũng Tàu, Hồ Tràm"),
    3: ("bac-giang", "Bắc Giang, Lục Ngạn"), 4: ("bac-kan", "Bắc Kạn, Ba Bể"), 5: ("bac-lieu", "Bạc Liêu"),
    6: ("bac-ninh", "Bắc Ninh"), 7: ("ben-tre", "Bến Tre"), 8: ("binh-dinh", "Bình Định, Quy Nhơn"),
    9: ("binh-duong", "Bình Dương"), 10: ("binh-phuoc", "Bình Phước, Đồng Xoài, Bù Gia Mập"),
    11: ("binh-thuan", "Bình Thuận, Phan Thiết, Mũi Né, La Gi"), 12: ("ca-mau", "Cà Mau, Đất Mũi, U Minh, Năm Căn"),
    13: ("can-tho", "Cần Thơ"), 14: ("cao-bang", "Cao Bằng, Bản Giốc, Pác Bó"), 15: ("da-nang", "Đà Nẵng, Bà Nà"),
    16: ("dak-lak", "Đắk Lắk, Buôn Ma Thuột, Hồ Lắk, Buôn Đôn"), 17: ("dak-nong", "Đắk Nông, Gia Nghĩa, Tà Đùng"),
    18: ("dien-bien", "Điện Biên"), 19: ("dong-nai", "Đồng Nai, Biên Hòa, Cát Tiên, Long Khánh"),
    20: ("dong-thap", "Cao Lãnh, Sa Đéc, Tràm Chim"), 21: ("gia-lai", "Gia Lai, Pleiku"),
    22: ("ha-giang", "Hà Giang, Đồng Văn, Mèo Vạc, Quản Bạ, Hoàng Su Phì"), 23: ("ha-nam", "Hà Nam, Phủ Lý, Tam Chúc"),
    24: ("ha-noi", "Hà Nội"), 25: ("ha-tinh", "Hà Tĩnh, Thiên Cầm"), 26: ("hai-duong", "Hải Dương"),
    27: ("hai-phong", "Hải Phòng, Đồ Sơn"), 28: ("hau-giang", "Hậu Giang, Vị Thanh"),
    29: ("sai-gon", "Hồ Chí Minh, Sài Gòn, HCM, TPHCM, Cần Giờ, Củ Chi"), 30: ("hoa-binh", "Hòa Bình, Mai Châu, Kim Bôi"),
    31: ("hung-yen", "Hưng Yên"), 32: ("khanh-hoa", "Khánh Hòa, Nha Trang, Cam Ranh"),
    33: ("kien-giang", "Kiên Giang, Rạch Giá, Hà Tiên"), 34: ("kon-tum", "Kon Tum, Măng Đen"),
    35: ("lai-chau", "Lai Châu, Sìn Hồ, Phong Thổ"), 36: ("lam-dong", "Lâm Đồng, Đà Lạt, Bảo Lộc"),
    37: ("lang-son", "Lạng Sơn, Mẫu Sơn, Bắc Sơn"), 38: ("lao-cai", "Lào Cai, Sa Pa, Sapa, Bắc Hà, Y Tý"),
    39: ("long-an", "Long An, Tân An, Mộc Hóa"), 40: ("nam-dinh", "Nam Định"),
    41: ("nghe-an", "Nghệ An, Vinh, Cửa Lò, Con Cuông, Kỳ Sơn"),
    42: ("ninh-binh", "Ninh Bình, Tràng An, Tam Cốc, Cúc Phương"), 43: ("ninh-thuan", "Ninh Thuận, Phan Rang, Vĩnh Hy"),
    44: ("phu-tho", "Phú Thọ, Việt Trì"), 45: ("phu-yen", "Phú Yên, Tuy Hòa, Sông Cầu"),
    46: ("quang-binh", "Quảng Bình, Đồng Hới, Phong Nha"), 47: ("quang-nam", "Quảng Nam, Tam Kỳ, Hội An, Mỹ Sơn"),
    48: ("quang-ngai", "Quảng Ngãi, Sa Huỳnh"),
    49: ("quang-ninh", "Quảng Ninh, Hạ Long, Vân Đồn, Móng Cái, Yên Tử, Cẩm Phả, Bình Liêu"),
    50: ("quang-tri", "Quảng Trị, Đông Hà, Khe Sanh"), 51: ("soc-trang", "Sóc Trăng"),
    52: ("son-la", "Sơn La, Mộc Châu, Tà Xùa, Quỳnh Nhai"), 53: ("tay-ninh", "Tây Ninh, Núi Bà Đen"),
    54: ("thai-binh", "Thái Bình"), 55: ("thai-nguyen", "Thái Nguyên"), 56: ("thanh-hoa", "Thanh Hóa, Sầm Sơn, Pù Luông"),
    57: ("thua-thien-hue", "Huế, Lăng Cô, Bạch Mã, A Lưới"), 58: ("tien-giang", "Tiền Giang, Mỹ Tho, Đồng Tháp, Cái Bè, Gò Công"),
    59: ("tra-vinh", "Trà Vinh"), 60: ("tuyen-quang", "Tuyên Quang, Na Hang"), 61: ("vinh-long", "Vĩnh Long"),
    62: ("vinh-phuc", "Vĩnh Phúc, Vĩnh Yên, Tam Đảo"), 63: ("yen-bai", "Yên Bái, Mù Cang Chải, Nghĩa Lộ, Tú Lệ"),
}
BUS_PROVINCE_OF = {town: code for code, (_, towns) in BUS_PROVINCES.items() for town in towns.split(", ")}
# Vài nơi Vexere có trang riêng, đúng hơn trang cả tỉnh
BUS_TOWNS = {
    "Đà Lạt": ("2399", "da-lat-lam-dong"), "Nha Trang": ("2359", "nha-trang-khanh-hoa"),
    "Vũng Tàu": ("213", "vung-tau-ba-ria-vung-tau"), "Phan Thiết": ("296", "phan-thiet-binh-thuan"),
    "Buôn Ma Thuột": ("2143", "buon-ma-thuot-dak-lak"), "Sa Pa": ("2424", "sa-pa-lao-cai"),
    "Mộc Châu": ("2585", "moc-chau-son-la"), "Vinh": ("2470", "vinh-nghe-an"),
    "Pleiku": ("2213", "pleiku-gia-lai"), "Rạch Giá": ("2432", "rach-gia-kien-giang"),
}
# Đảo không có xe khách tới: đi xe đến nơi có tàu
ISLAND_PORTS = {
    "Phú Quốc": "Rạch Giá", "Nam Du": "Rạch Giá", "Côn Đảo": "Vũng Tàu", "Phú Quý": "Phan Thiết",
    "Lý Sơn": "Quảng Ngãi", "Cù Lao Chàm": "Hội An", "Cồn Cỏ": "Đông Hà", "Cô Tô": "Vân Đồn",
    "Quan Lạn": "Vân Đồn", "Cát Bà": "Hải Phòng",
}

# Nút hỏi vị trí chạy trong trình duyệt; chỉ hỏi khi người dùng bấm
LOCATE_PAGE = """<!DOCTYPE html><html lang="vi"><meta charset="utf-8"><style>
body { margin: 0; font-family: "Source Sans Pro", "Source Sans", sans-serif; color: #4C6468; }
button { width: 100%; height: 42px; border: 1px solid #1F6F6B; border-radius: 10px; background: #fff; color: #1F6F6B;
  font: inherit; font-size: 16px; font-weight: 600; cursor: pointer; }
button:hover, button:focus-visible { background: #E6F0EB; } button:disabled { opacity: .6; cursor: default; }
p { margin: 6px 0 0; font-size: 13px; line-height: 1.35; }</style>
<button id="go">📍 Lấy vị trí của tôi</button><p id="note" role="status"></p><script>
const send = (type, data) => parent.postMessage({isStreamlitMessage: true, type: "streamlit:" + type, ...data}, "*");
const go = document.getElementById("go"), note = document.getElementById("note");
const say = text => { note.textContent = text; send("setFrameHeight", {height: document.body.scrollHeight + 4}); };
send("componentReady", {apiVersion: 1}); say("");
new ResizeObserver(() => send("setFrameHeight", {height: document.body.scrollHeight + 4})).observe(document.body);
go.onclick = () => {
  const other = " Bạn chọn nơi đang ở trong ô bên cạnh nhé.";
  if (!navigator.geolocation) return say("Trình duyệt này không hỗ trợ lấy vị trí." + other);
  go.disabled = true; say("Trình duyệt sẽ hỏi, bạn bấm Cho phép.");
  navigator.geolocation.getCurrentPosition(at => {
    go.disabled = false; say("");
    send("setComponentValue", {dataType: "json", value: {lat: at.coords.latitude, lon: at.coords.longitude, at: Date.now()}});
  }, error => {
    go.disabled = false;
    say((error.code === 1 ? "Trình duyệt đang chặn vị trí." : "Chưa lấy được vị trí.") + other);
  }, {timeout: 15000, maximumAge: 300000});
};
</script></html>"""


@st.cache_resource
def _locate_button():
    import streamlit.components.v1 as components
    folder = tempfile.mkdtemp(prefix="vi_tri_")
    with open(os.path.join(folder, "index.html"), "w", encoding="utf-8") as f:
        f.write(LOCATE_PAGE)
    return components.declare_component("lay_vi_tri", path=folder)


def _flight_key():
    try:
        return str(st.secrets.get("SERPAPI_KEY", "")).strip()
    except Exception:  # máy không có tệp secrets.toml
        return ""


def _now_vn():
    return datetime.now(timezone(timedelta(hours=7)))


def airports_near(point, reach=130):
    """Sân bay trong tầm reach km của một nơi: gần nhất, thêm sân bay lớn nếu cũng gần; [] nếu không có."""
    island = _island(point)
    away = {}
    for code, (_, lat, lon) in AIRPORTS.items():
        ground = _island((lat, lon))
        if ground is None or ground == island:  # sân bay trên đảo chỉ dành cho người ở đảo đó
            away[code] = distance_km(point, (lat, lon))
    own = [code for code in away if island is not None and _island(AIRPORTS[code][1:]) == island]
    if own:
        return own
    first = min(away, key=away.get)
    if away[first] > 130:  # đằng nào cũng đi xe xa thì bay tới sân bay lớn, nhiều chuyến hơn
        first = min((code for code in BIG_AIRPORTS), key=away.get)
        return [first] if away[first] <= reach else []
    return [code for code in sorted(away, key=away.get)
            if away[code] <= reach and (code == first or code in BIG_AIRPORTS)]


def flights_page(origins, targets, day, back=""):
    """Link Google Flights mở sẵn chặng và ngày bay: một chiều, hoặc khứ hồi nếu có ngày về."""
    return "https://www.google.com/travel/flights?" + urlencode({
        "q": f"Flights from {origins[0]} to {targets[0]} on {day} " + (f"through {back}" if back else "oneway"), "hl": "vi", "gl": "VN", "curr": "VND"})


def read_flights(reply, origins, targets, day):
    """Lấy các chuyến đúng chặng, đúng ngày từ kết quả tra; dòng nào thiếu thông tin thì bỏ."""
    rows = []
    for offer in (reply.get("best_flights") or []) + (reply.get("other_flights") or []):
        try:
            legs = offer["flights"]
            start, end = legs[0]["departure_airport"], legs[-1]["arrival_airport"]
            leave = datetime.strptime(start["time"], "%Y-%m-%d %H:%M")
            land = datetime.strptime(end["time"], "%Y-%m-%d %H:%M")
            row = {
                "from": start["id"], "to": end["id"], "leave": leave, "land": land,
                "airline": ", ".join(dict.fromkeys(leg["airline"] for leg in legs)),
                "number": ", ".join(str(leg.get("flight_number", "")) for leg in legs),
                "stops": [leg["arrival_airport"]["id"] for leg in legs[:-1]],
                "price": offer.get("price") if isinstance(offer.get("price"), (int, float)) else None,
            }
        except (KeyError, IndexError, TypeError, ValueError):
            continue
        if row["from"] in origins and row["to"] in targets and str(leave.date()) == day and row not in rows:
            rows.append(row)
    return sorted(rows, key=lambda r: (r["price"] is None, r["price"] or 0, r["leave"]))


def search_flights(origins, targets, day, people, secret):
    """Tra vé ngay lúc này. Trả về {"rows", "link", "error"}; không bao giờ kèm khóa trong lời báo lỗi."""
    failed = {"rows": [], "link": "", "error": "Chưa tra được vé, có thể mạng đang chậm. Bạn thử lại sau ít phút nhé."}
    try:
        reply = requests.get(FLIGHT_URL, timeout=90, params={
            "engine": "google_flights", "type": 2, "departure_id": ",".join(origins), "arrival_id": ",".join(targets),
            "outbound_date": day, "adults": people, "currency": "VND", "hl": "vi", "gl": "vn",
            # Lấy số liệu mới và giống trang Google Flights, chấp nhận chậm hơn
            "deep_search": "true", "no_cache": "true", "api_key": secret})
        body = reply.json()
    except (requests.RequestException, ValueError):
        return failed
    if not isinstance(body, dict):
        return failed
    problem = str(body.get("error", ""))
    if reply.status_code == 401:
        return {**failed, "error": "Khóa SERPAPI_KEY chưa đúng. Hãy chép lại khóa từ trang SerpApi vào Secrets."}
    if reply.status_code == 429:
        return {**failed, "error": "Đã hết lượt tra vé của gói SerpApi. Bạn xem trực tiếp trên Google Flights nhé."}
    if reply.status_code != 200 or (problem and "any results" not in problem):
        return failed
    link = str((body.get("search_metadata") or {}).get("google_flights_url", ""))
    return {"rows": read_flights(body, origins, targets, day), "error": "",
            "link": link if link.startswith("https://www.google.com/") else ""}


def choose_ticket(data, trip, slot, ticket):
    trip["tickets"] = {**trip_tickets(trip), slot: ticket}
    save_data(data)


def remove_ticket(data, trip, slot):
    trip["tickets"] = {k: v for k, v in trip_tickets(trip).items() if k != slot}
    save_data(data)


def show_chosen_tickets(data, trip):
    """Vé đã chọn, đang được cộng vào chi phí dự kiến."""
    chosen = {slot: ticket for slot, ticket in trip_tickets(trip).items() if not slot.startswith("own_")}
    if not chosen:
        return
    members = int(trip.get("members", 1) or 1)
    st.markdown("**🎫 Vé đã chọn**")
    for slot, ticket in chosen.items():
        icon, way = TICKET_SLOTS[slot]
        day = str(ticket.get("day", ""))
        c1, c2 = st.columns([5, 1], vertical_alignment="center")
        with c1:
            when = f"{date.fromisoformat(day):%d/%m/%Y}" if _is_day(day) else ""
            show_html(f'<div class="tix"><div><b>{icon} {way} {when}</b><small>{html.escape(str(ticket.get("route", "")))}</small></div>'
                      f'<div><b>{html.escape(str(ticket.get("title", "")))}</b><small>{html.escape(str(ticket.get("note", "")))}</small></div>'
                      f'<div class="price"><b>{ticket["price_per_person"]:,.0f} đ</b><small>mỗi người</small></div></div>')
        with c2:
            links = [link for link in (ticket.get("site"), ticket.get("page"))
                     if isinstance(link, str) and link.startswith("https://")]
            if links:
                st.link_button("Mua vé", links[0], type="primary", use_container_width=True)
            st.button("Bỏ vé", key=f"drop_{slot}_{trip['id']}", use_container_width=True,
                      on_click=remove_ticket, args=(data, trip, slot))
        planned = trip["start_date" if slot.startswith("go") else "end_date"]
        if day != planned and planned >= str(_now_vn().date()):
            st.warning(f"Vé {way.lower()} này là của ngày {when or 'khác'}, còn chuyến ghi ngày "
                       f"{date.fromisoformat(planned):%d/%m/%Y}. Nếu bạn không cố ý thì hãy chọn lại vé.")
    st.caption("Bấm Mua vé để sang trang bán vé, nhớ chọn lại đúng chặng, ngày và giờ.")


def save_own_price(data, trip, slot):
    price = st.session_state.get(f"{slot}_{trip['id']}")
    if price:
        choose_ticket(data, trip, slot, {"price_per_person": int(price)})
    else:
        remove_ticket(data, trip, slot)


def show_ticket_prices(data, trip):
    """Hai ô để tự nhập giá vé đã mua; nhập xong là cộng vào chi phí dự kiến."""
    saved = trip_tickets(trip)
    for (slot, box) in zip(("own_flight", "own_bus"), st.columns(2)):
        icon, label = TICKET_SLOTS[slot]
        # Giá đã lưu đặt qua session_state, vì nếu đặt làm giá trị mặc định thì người dùng không xóa trống ô được
        if f"{slot}_{trip['id']}" not in st.session_state:
            st.session_state[f"{slot}_{trip['id']}"] = saved[slot]["price_per_person"] if slot in saved else None
        with box:
            st.number_input(f"{icon} {label} mỗi người (đ)", min_value=0, step=50_000, key=f"{slot}_{trip['id']}",
                            value=None, placeholder="Tự nhập giá",
                            on_change=save_own_price, args=(data, trip, slot),
                            help="Đi khứ hồi thì nhập tổng tiền cả chiều đi và chiều về. Xóa số để bỏ ra khỏi chi phí.")
    each, members = ticket_cost(trip), int(trip.get("members", 1) or 1)
    if each:
        st.caption(f"Đã cộng tiền vé vào chi phí dự kiến: {each:,.0f} đ mỗi người"
                   + (f", {each * members:,.0f} đ cho {members} người." if members > 1 else "."))
    else:
        st.caption("Nhập giá vé rồi bấm Enter, ứng dụng sẽ cộng vào chi phí dự kiến. Đi khứ hồi thì nhập tổng cả hai chiều.")


def flight_row_html(row, people):
    later = (row["land"].date() - row["leave"].date()).days
    stops = f"Dừng ở {', '.join(row['stops'])}" if row["stops"] else "Bay thẳng"
    if row["price"] is None:
        price = "<small>Google chưa có giá, chưa chắc còn vé</small>"
    else:
        price = (f"<b>{row['price'] / people:,.0f} đ</b><small>mỗi người"
                 + (f", {row['price']:,.0f} đ cho {people} người" if people > 1 else "") + "</small>")
    return (f'<div class="tix"><div><b>{row["leave"]:%H:%M} – {row["land"]:%H:%M}'
            f'{f" (+{later} ngày)" if later else ""}</b><small>{html.escape(row["from"])} đến {html.escape(row["to"])}</small></div>'
            f'<div><b>{html.escape(row["airline"])}</b><small>{html.escape(row["number"])}. {html.escape(stops)}</small></div>'
            f'<div class="price">{price}</div></div>')


def airline_site(name):
    """Trang của hãng nếu cả hành trình bay cùng một hãng đã biết, không thì để trống."""
    found = {site for word, site in AIRLINE_SITES.items() if word in name.lower()}
    return found.pop() if len(found) == 1 and "," not in name else ""


def run_flight_searches(keys):
    """Tra vé cho một hoặc hai chiều rồi vẽ lại trang."""
    if st.session_state.get("flight_count", 0) + len(keys) > FLIGHT_SEARCHES:
        st.warning("Bạn đã tra khá nhiều lần. Hãy xem tiếp trực tiếp trên Google Flights nhé.")
        return
    st.session_state.flight_count = st.session_state.get("flight_count", 0) + len(keys)
    with st.spinner("Đang tra vé, có thể mất nửa phút..."), ThreadPoolExecutor(max_workers=2) as pool:
        secret = _flight_key()
        results = list(pool.map(lambda key: search_flights(*key, secret), keys))
    for key, result in zip(keys, results):
        st.session_state.setdefault("flights", {})[key] = {**result, "at": _now_vn()}
    st.rerun()


def show_flights(data, trip, slot, origins, targets, day, a, b):
    """Các chuyến bay tra được của một chiều, từ a đến b; chọn chuyến nào thì giá chuyến đó được cộng vào chi phí."""
    members = int(trip.get("members", 1) or 1)
    people = min(members, 9)  # Google Flights chỉ tra tối đa 9 người một lần
    key = (tuple(origins), tuple(targets), day, people)
    found = st.session_state.get("flights", {})
    if key not in found:
        return
    word = "Chiều đi" if slot.startswith("go") else "Chiều về"
    st.markdown(f"**{word}: {a} đến {b}, {date.fromisoformat(day):%d/%m/%Y}**")
    result = found.get(key)
    page = result.get("link") or flights_page(origins, targets, day)
    minutes = int((_now_vn() - result["at"]).total_seconds() // 60)
    if result["error"]:
        st.warning(result["error"])
    else:
        priced = [row for row in result["rows"] if row["price"] is not None]
        if priced:
            for number, row in enumerate(priced[:6]):
                c1, c2 = st.columns([5, 1], vertical_alignment="center")
                with c1:
                    show_html(flight_row_html(row, people))
                with c2:
                    st.button("Chọn", key=f"take_{slot}_{number}", disabled=minutes >= 15, use_container_width=True,
                              on_click=choose_ticket, args=(data, trip, slot, {
                                  "day": day, "route": f"{row['from']} đến {row['to']}, {row['leave']:%H:%M} – {row['land']:%H:%M}",
                                  "title": row["airline"], "page": page, "site": airline_site(row["airline"]), "price_per_person": round(row["price"] / people),
                                  "note": f"{row['number']}. Giá lúc {result['at']:%H:%M ngày %d/%m}"}))
        elif result["rows"]:
            show_html("".join(flight_row_html(row, people) for row in result["rows"][:3]))
        else:
            st.info("Google Flights không trả về chuyến nào cho ngày này. Có thể đã hết vé, chưa mở bán "
                    "hoặc không có chuyến; hãy bấm nút dưới để xem lại cho chắc.")
        old = " Kết quả đã cũ, hãy bấm tra lại rồi mới chọn vé." if minutes >= 15 else ""
        more = f" Đang hiện {min(6, len(priced))} trong {len(priced)} chuyến có giá, rẻ nhất trước." if priced else ""
        st.caption(f"Lấy từ Google Flights lúc {result['at']:%H:%M ngày %d/%m}.{more}{old} Vé có thể hết hoặc đổi giá "
                   "bất cứ lúc nào, hãng bay xác nhận lúc bạn đặt."
                   + (f" Nhóm {members} người: chỉ tra được 9 người một lần." if members > 9 else ""))
    st.link_button(f"Mua vé {word.lower()} trên Google Flights", page, use_container_width=True)


def bus_stop(town, point):
    """(nơi đi xe, mã Vexere, tên trong link, có phải đi tàu thêm không) hoặc None."""
    port = ISLAND_PORTS.get(town)
    if not port and _island(point) is not None and town not in BUS_PROVINCE_OF:
        return None
    name = port or town
    if name not in BUS_PROVINCE_OF:
        near = nearest_town(point)
        if not near or near[0] not in BUS_PROVINCE_OF:
            return None
        name = near[0]
    code = BUS_PROVINCE_OF[name]
    return (name, *BUS_TOWNS.get(name, (f"1{code}", BUS_PROVINCES[code][0])), bool(port), code)


def bus_page(start, end):
    return f"https://vexere.com/vi-VN/ve-xe-khach-tu-{start[2]}-di-{end[2]}-{start[1]}t{end[1]}1.html"


def bus_button(start, end, day):
    """Nút mở đúng trang của tuyến xe khách trên Vexere."""
    if not start or not end or start[4] == end[4]:
        st.caption("Không có tuyến xe khách phù hợp cho chặng này.")
        return
    st.link_button(f"🚌 Vé xe {start[0]} đi {end[0]}, ngày {date.fromisoformat(day):%d/%m}", bus_page(start, end),
                   use_container_width=True, help="Mở Vexere. Sang đó bạn chọn lại ngày đi để xem giá và chỗ trống.")
    if start[3] or end[3]:
        st.caption(f"Đi tàu từ đảo vào {start[0]} trước." if start[3] else f"Từ {end[0]} đi tiếp bằng tàu ra đảo.")


def show_tickets(data, trip):
    """Hỏi người dùng đang ở đâu rồi gợi ý vé máy bay và vé xe tới nơi đến."""
    section_title("Vé từ chỗ bạn đến nơi chơi")
    today = str(_now_vn().date())
    show_chosen_tickets(data, trip)
    if trip["end_date"] < today:
        st.info("Chuyến đi đã kết thúc nên không còn vé để xem.")
        return
    towns, trip_id = plan_towns(), trip["id"]
    key = f"origin_{trip_id}"
    with st.container(border=True):
        c1, c2 = st.columns(2, vertical_alignment="bottom")
        with c2:
            here = _locate_button()(key=f"locate_{trip_id}", default=None)
        if isinstance(here, dict) and here.get("at") != st.session_state.get(f"located_{trip_id}"):
            st.session_state[f"located_{trip_id}"] = here.get("at")
            point = (float(here["lat"]), float(here["lon"]))
            near = min(towns, key=lambda name: distance_km(point, towns[name]))
            if distance_km(point, towns[near]) <= 120:
                st.session_state[key] = near
                st.session_state[f"located_text_{trip_id}"] = near
            else:
                st.warning("Vị trí của bạn nằm ngoài Việt Nam, ứng dụng chỉ gợi ý vé trong nước. "
                           "Bạn chọn nơi sẽ xuất phát ở ô bên cạnh nhé.")
        known = trip.get("origin") or st.session_state.get("last_origin")
        if key not in st.session_state:
            st.session_state[key] = known if known in towns else None
        with c1:
            origin = st.selectbox("Bạn đang ở đâu?", list(towns), key=key, placeholder="Chọn nơi xuất phát")
        if origin and origin == st.session_state.get(f"located_text_{trip_id}"):
            st.caption(f"Vị trí của bạn gần {origin} nhất. Nếu chưa đúng, hãy chọn lại trong ô trên. "
                       "Ứng dụng chỉ lưu tên nơi này, không lưu tọa độ.")
        if origin and origin != trip.get("origin"):
            trip["origin"] = origin
            save_data(data)
        if not origin:
            st.caption("Bấm nút lấy vị trí hoặc chọn trong ô, ứng dụng sẽ gợi ý vé cho ngày đi và ngày về của chuyến này.")
            return
        st.session_state.last_origin = origin

        target = find_town(trip.get("destination", ""))
        if not target:
            st.info("Chưa biết chuyến này đi đâu để tìm vé. Hãy sửa điểm đến thành tên tỉnh hoặc nơi du lịch, ví dụ Đà Lạt.")
            return
        a, b = (origin, towns[origin]), (target[0], tuple(target[1]))
        if distance_km(a[1], b[1]) < 20:
            st.success(f"Bạn đang ở ngay {b[0]} rồi, không cần vé máy bay hay xe khách.")
            return
        mode = st.radio("Bạn cần vé nào?", ["both", "go", "back"], key=f"way_{trip_id}", horizontal=True, format_func={
            "both": "Khứ hồi", "go": f"Chỉ chiều đi: {a[0]} đến {b[0]}", "back": f"Chỉ chiều về: {b[0]} đến {a[0]}"}.get)
        sides = ["go", "back"] if mode == "both" else [mode]
        days, first = {}, today
        for side, box in zip(sides, st.columns(2)):
            planned = trip["start_date" if side == "go" else "end_date"]
            word = "đi" if side == "go" else "về"
            with box:
                # Ngày của chuyến đã qua thì để ngày sớm nhất còn đi được, người dùng đổi được
                days[side] = str(st.date_input(
                    f"Ngày {word}", value=date.fromisoformat(max(planned, first)), min_value=date.fromisoformat(first),
                    format="DD/MM/YYYY", key=f"ticket_day_{trip_id}_{side}_{planned}_{first}"))
                if planned < today:
                    st.caption(f"Ngày {word} của chuyến, {date.fromisoformat(planned):%d/%m/%Y}, đã qua nên đang để hôm nay. "
                               "Bạn có thể chọn ngày khác.")
            first = days[side]  # ngày về không thể trước ngày đi

        # Đi xa thì chấp nhận sân bay xa hơn rồi đi xe tiếp, ví dụ Sài Gòn đi Sa Pa bay tới Nội Bài
        reach = 350 if distance_km(a[1], b[1]) >= 500 else 130
        origins, targets = airports_near(a[1], reach), airports_near(b[1], reach)
        island = _island(a[1]) != _island(b[1])
        fly = bool(origins and targets and not set(origins) & set(targets)
                   and (island or distance_km(a[1], b[1]) >= 200))
        ends = {"go": (a, b, origins, targets), "back": (b, a, targets, origins)}
        if fly:
            kind = "khứ hồi" if mode == "both" else "chiều đi" if mode == "go" else "chiều về"
            _, _, leave, land = ends[sides[0]]
            page = flights_page(leave, land, days[sides[0]], days["back"] if mode == "both" else "")
            if _flight_key():
                people = min(int(trip.get("members", 1) or 1), 9)
                c1, c2 = st.columns(2)
                with c1:
                    search = st.button(f"✈️ Tra vé máy bay {kind}", type="primary", use_container_width=True, key="flight_search")
                with c2:
                    st.link_button(f"Vé máy bay {kind} trên Google Flights", page, use_container_width=True)
                if search:
                    run_flight_searches([(tuple(ends[s][2]), tuple(ends[s][3]), days[s], people) for s in sides])
            else:
                st.link_button(f"✈️ Vé máy bay {kind} trên Google Flights", page, type="primary", use_container_width=True)
        for side, box in zip(sides, st.columns(len(sides))):
            with box:
                bus_button(bus_stop(*ends[side][0]), bus_stop(*ends[side][1]), days[side])
        if fly:
            for name, point, codes in ((*a, origins), (*b, targets)):
                km = distance_km(point, AIRPORTS[codes[0]][1:])
                if km >= 60:
                    st.caption(f"Sân bay {AIRPORTS[codes[0]][0]} cách {name} khoảng {km_text(km * 1.35)} đường bộ.")
            if _flight_key():
                for side in sides:
                    start, end, leave, land = ends[side]
                    show_flights(data, trip, f"{side}_flight", leave, land, days[side], start[0], end[0])


SCHEDULE_MODES = ["✍️ Tự thêm hoạt động", "✨ Gợi ý sẵn lịch trình"]


def page_schedule(data):
    # ==================== HERO ====================
    hero("bien", "Lập lịch trình",
         "Sắp xếp hoạt động, thời gian và địa điểm cho từng ngày.", page="schedule")
    guest_notice()

    if not data.get("trips"):
        st.info("Chưa có chuyến đi. Vui lòng tạo chuyến đi trước.")
        return

    # ==================== CHỌN CHUYẾN ĐI ====================
    trip_names = {
        t["id"]: f"{t['name']} ({t['destination']})"
        for t in data["trips"]
    }

    # Chọn theo mã chuyến đi để các nút "Xem lịch trình" mở đúng chuyến
    trip_id = st.selectbox(
        "✈️ Chọn chuyến đi",
        list(trip_names),
        format_func=trip_names.get,
        key="schedule_trip_select"
    )

    idx = list(trip_names).index(trip_id)
    trip = data["trips"][idx]
    days = get_trip_days(trip)

    if not days:
        st.warning("Chuyến đi chưa có ngày hợp lệ.")
        return

    if not isinstance(trip.get("schedule"), dict):
        trip["schedule"] = {}

    for day in days:
        if not isinstance(trip["schedule"].get(day), list):
            trip["schedule"][day] = []

    # ==================== THỐNG KÊ ====================
    total_activities = sum(
        len(trip["schedule"][day]) for day in days
    )

    total_days = len(days)
    planned_days = sum(
        1 for day in days if trip["schedule"][day]
    )

    stats = [
        ("Số ngày", total_days),
        ("Hoạt động", total_activities),
        ("Ngày đã lên lịch", f"{planned_days}/{total_days}"),
    ]

    stats_strip(stats)

    # ==================== VÉ ĐẾN NƠI ====================
    show_tickets(data, trip)
    show_ticket_prices(data, trip)

    # ==================== CHỌN CÁCH LÊN LỊCH ====================
    mode = st.radio("Bạn muốn lên lịch cách nào?", SCHEDULE_MODES, horizontal=True, key="schedule_mode")
    if mode == SCHEDULE_MODES[1]:
        page_suggest(data, trip, days)
        return
    # Đang sửa lịch đã lưu mà quay về đây thì bỏ bản sửa dở, để không ghi đè thay đổi mới
    if st.session_state.get("plans", {}).get(trip_id, {}).get("replaces"):
        discard_plan(trip_id)
    if "plan_saved" in st.session_state:
        st.success(st.session_state.pop("plan_saved"))

    # ==================== THỜI TIẾT ====================
    section_title("Thời tiết những ngày đi")
    weather = show_weather(trip, days)

    # ==================== TỔNG HỢP CHI PHÍ ====================
    section_title("Quản lý chi phí chuyến đi")

    budget = float(trip.get("budget", 0) or 0)
    members = int(trip.get("members", 1) or 1)

    expense_totals = {cat: 0 for cat in EXPLORE_CATS}

    total_expense = 0

    for day in days:
        for activity in trip["schedule"][day]:

            price = int(
                activity.get("price_per_person", 0) or 0
            )

            # Tính theo số thành viên hiện tại
            amount = price * members

            total_expense += amount

            cat = activity.get("category", "")

            if cat in expense_totals:
                expense_totals[cat] += amount

    ticket_total = ticket_cost(trip) * members
    total_expense += ticket_total
    remaining = budget - total_expense

    # ==================== THÔNG TIN CHI PHÍ ====================
    stats_strip([
        ("Thành viên", f"{members} người"),
        ("Ngân sách ban đầu", f"{budget:,.0f} đ"),
        ("Chi phí dự kiến", f"{total_expense:,.0f} đ"),
        ("Dự kiến mỗi người", f"{total_expense / members:,.0f} đ"),
        ("Còn lại", f"{remaining:,.0f} đ"),
    ])

    # ==================== CHI TIẾT TỪNG LOẠI ====================
    show_html('<div class="cost">'
              '<div><div class="pemoji" style="background:#E6F0EB">🎫</div><div><small>Vé đi lại</small>'
              f'<b>{ticket_total:,.0f} đ</b></div></div>' + "".join(
        f'<div><div class="pemoji" style="background:{EXPLORE_CATS[cat][2]}">'
        f'{EXPLORE_CATS[cat][0]}</div><div><small>{EXPLORE_CATS[cat][1]}</small>'
        f'<b>{expense_totals[cat]:,.0f} đ</b></div></div>'
        for cat in expense_totals) + "</div>")

    # ==================== SO SÁNH NGÂN SÁCH ====================
    if budget > 0:

        progress = min(total_expense / budget, 1.0)

        st.progress(progress)

        st.caption(
            f"Đã sử dụng {progress * 100:.1f}% ngân sách"
        )

        if total_expense > budget:
            st.error(
                f"⚠️ Vượt ngân sách "
                f"{total_expense - budget:,.0f} VNĐ!"
            )
        else:
            st.success(
                f"✅ Còn dư {remaining:,.0f} VNĐ."
            )

    else:
        st.warning("Chuyến đi chưa có ngân sách.")

    # ==================== XUẤT FILE PDF ====================
    section_title("Xuất lịch trình")

    try:
        pdf_file = create_schedule_pdf(trip, days, packing_list(trip, days, weather)[0])

        st.download_button(
            label="📥 Tải toàn bộ lịch trình (PDF)",
            data=pdf_file,
            file_name=f"Lich_trinh_chuyen_di_{idx + 1}.pdf",
            mime="application/pdf",
            use_container_width=True,
            type="primary"
        )

    except Exception as e:
        st.error(f"Không thể tạo file PDF: {e}")
    st.caption("Cuối file PDF có danh sách đồ mang đi.")
    st.button("🎒 Xem và sửa đồ mang đi", on_click=go_to_packing, args=(trip_id,))

    # ==================== THÊM HOẠT ĐỘNG ====================
    section_title("Thêm hoạt động mới")

    selected_day = st.selectbox(
        "📅 Chọn ngày",
        days,
        format_func=lambda d: (
            f"Ngày {days.index(d) + 1}, "
            f"{datetime.strptime(d, '%Y-%m-%d'):%d/%m/%Y}"),
        key=f"schedule_day_{idx}"
    )

    with st.container():
        with st.form("add_activity_form"):
            c1, c2 = st.columns(2)

            with c1:
                activity_name = st.text_input(
                    "Tên hoạt động *",
                    placeholder="VD: Tham quan Hồ Gươm"
                )

                activity_location = st.text_input(
                    "Địa điểm",
                    placeholder="VD: Hồ Gươm, Hà Nội"
                )

            with c2:
                activity_start = st.time_input(
                    "Bắt đầu",
                    value=datetime.strptime("08:00", "%H:%M").time()
                )

                activity_end = st.time_input(
                    "Kết thúc",
                    value=datetime.strptime("09:00", "%H:%M").time()
                )

            activity_position_text = st.text_input(
                "Vị trí trên bản đồ (không bắt buộc)",
                placeholder="VD: 21.0287, 105.8523",
                help="Trong Google Maps, bấm chuột phải vào địa điểm rồi bấm vào "
                     "dòng tọa độ để chép, sau đó dán vào đây."
            )

            activity_note = st.text_area(
                "Ghi chú",
                placeholder="Nhập nội dung cần lưu ý..."
            )

            submitted = st.form_submit_button(
                "➕ Thêm vào lịch trình",
                use_container_width=True,
                type="primary"
            )

            if submitted:
                start = activity_start.strftime("%H:%M")
                end = activity_end.strftime("%H:%M")
                position = parse_position(activity_position_text)

                if not activity_name.strip():
                    st.warning("Vui lòng nhập tên hoạt động.")
                elif time_to_min(start) >= time_to_min(end):
                    st.error("Giờ kết thúc phải sau giờ bắt đầu!")
                elif has_conflict(trip["schedule"][selected_day], start, end):
                    st.error("⚠️ Trùng thời gian với hoạt động khác!")
                elif activity_position_text.strip() and not position:
                    st.error("Chưa đọc được vị trí. Hãy dán tọa độ dạng 21.0287, 105.8523.")
                else:
                    activity = {
                        "id": str(uuid.uuid4()),
                        "name": activity_name.strip(),
                        "location": activity_location.strip(),
                        "start_time": start,
                        "end_time": end,
                        "note": activity_note.strip()
                    }
                    if position:
                        activity["lat"], activity["lon"] = position
                    trip["schedule"][selected_day].append(activity)

                    save_data(data)
                    st.rerun()

    # ==================== BẢN ĐỒ ====================
    section_title("Bản đồ chuyến đi")
    show_trip_map(trip, days, trip_id)

    # ==================== LỊCH TRÌNH CHI TIẾT ====================
    section_title("Lịch trình chi tiết")

    for day_index, day in enumerate(days):
        activities = trip["schedule"][day]

        with st.expander(
            f"Ngày {day_index + 1}, "
            f"{datetime.strptime(day, '%Y-%m-%d'):%d/%m/%Y} "
            f"({len(activities)} hoạt động)",
            expanded=True
        ):

            forecast = weather_line(weather, day)
            if forecast:
                show_html(forecast)

            if not activities:
                st.info("Chưa có hoạt động nào trong ngày này.")
                continue

            # Xếp theo giờ để thấy đúng thứ tự đi trong ngày
            ordered = sorted(activities, key=_pdf_minutes)

            for i, activity in enumerate(ordered):

                col1, col2 = st.columns([5, 1])

                with col1:
                    start = html.escape(str(
                        activity.get("time", activity.get("start_time", ""))
                    ))
                    end = html.escape(str(activity.get("end_time", "")))
                    emoji, _, bg, _ = EXPLORE_CATS.get(
                        activity.get("category", ""), ("📍", "", "#DDEFEA", ""))
                    last = " last" if i == len(ordered) - 1 else ""

                    name = html.escape(
                        str(activity.get("name", "Hoạt động"))
                    )
                    address = activity_address(activity)
                    location = html.escape(
                        address or str(activity.get("location", ""))
                    )
                    if location:
                        search = [activity.get("venue") or str(activity.get("name", "")),
                                  activity.get("address") or str(activity.get("location", ""))]
                        location += " " + _map_link("Xem bản đồ", *search)
                    note = html.escape(
                        str(activity.get("note", ""))
                    )

                    end_html = f"<small>{end}</small>" if end else ""
                    note_html = f'<div class="activity-note">{note}</div>' if note else ""
                    show_html(f"""
                    <div class="stop{last}">
                        <div class="when">{start}{end_html}</div>
                        <div class="pin" style="background:{bg}">{emoji}</div>
                        <div class="what">
                            <div class="activity-name">{name}</div>
                            <div class="activity-info">{location if location else "Chưa có địa điểm"}</div>
                            {note_html}
                            {travel_html(activity, ordered[i + 1]) if not last else ""}
                        </div>
                    </div>
                    """)

                with col2:
                    if st.button(
    "🗑️ Xóa",
    key=f"delete_{idx}_{day}_{i}",
    type="primary"
):
                        activities.remove(activity)
                        save_data(data)
                        st.rerun()

                    with st.popover("📍 Vị trí", help="Chọn quán hoặc sửa vị trí trên bản đồ"):
                        place_key = f"{trip_id}_{day}_{activity.get('id', i)}"
                        shops = place_info(str(activity.get("name", "")),
                                           str(activity.get("location", ""))).get("e", [])
                        if shops:
                            shop = st.selectbox("Quán gợi ý", shops, format_func=shop_text,
                                                key=f"shop_{place_key}")
                            if st.button("Chọn quán này", key=f"save_shop_{place_key}"):
                                set_shop(activity, shop)
                                save_data(data)
                                st.rerun()
                        typed = st.text_input(
                            "Dán tọa độ từ Google Maps",
                            placeholder="21.0287, 105.8523",
                            key=f"position_{place_key}"
                        )
                        typed_address = st.text_input(
                            "Địa chỉ (không bắt buộc)",
                            placeholder="VD: 24 Lê Văn Hưu, Hà Nội",
                            key=f"address_{place_key}"
                        )
                        if st.button("Lưu vị trí", key=f"save_position_{place_key}"):
                            position = parse_position(typed)
                            if position:
                                activity["lat"], activity["lon"] = position
                                activity.pop("venue", None)
                                activity["address"] = typed_address.strip()
                                save_data(data)
                                st.rerun()
                            else:
                                st.error("Chưa đọc được tọa độ này.")

            if len(ordered) > 1:
                st.link_button("🧭 Mở đường đi cả ngày trên Google Maps", maps_directions(ordered))


# ==================== ĐỒ MANG ĐI ====================
# Món gợi ý được tính lại mỗi lần mở, theo thời tiết, nơi đến, vé và số ngày. Trong chuyến đi chỉ lưu:
#   packing: món người dùng tự thêm [{"name"}]
#   packing_marks: món đã xếp hoặc đã bỏ {tên món: {"group", "done", "hidden"}}
PACK_OWN = "Đồ mình thêm"
PACK_GROUPS = {"Theo chuyến này": "🧭", PACK_OWN: "✍️", "Giấy tờ và tiền": "🪪", "Quần áo": "👕",
               "Vệ sinh cá nhân": "🧴", "Thuốc và sức khỏe": "💊", "Đồ điện tử": "🔌", "Đồ lặt vặt": "🎒"}
PACK_MAX_OWN = 100

# Nơi có biển, để gợi ý đồ tắm dù chưa thêm hoạt động nào (tên theo WEATHER_TOWNS)
PACK_BEACH_TOWNS = {
    "Hạ Long", "Cát Bà", "Đồ Sơn", "Cô Tô", "Vân Đồn", "Quan Lạn", "Sầm Sơn", "Cửa Lò", "Thiên Cầm", "Đồng Hới",
    "Cồn Cỏ", "Lăng Cô", "Đà Nẵng", "Hội An", "Cù Lao Chàm", "Lý Sơn", "Sa Huỳnh", "Quy Nhơn", "Sông Cầu", "Tuy Hòa",
    "Phú Yên", "Nha Trang", "Khánh Hòa", "Cam Ranh", "Vĩnh Hy", "Phan Rang", "Ninh Thuận", "Phan Thiết", "Mũi Né",
    "Bình Thuận", "La Gi", "Phú Quý", "Vũng Tàu", "Hồ Tràm", "Côn Đảo", "Phú Quốc", "Nam Du", "Hà Tiên"}
# Nơi trên cao, mát lạnh quanh năm: dùng khi chưa xem được thời tiết
PACK_COOL_TOWNS = {"Sapa", "Sa Pa", "Y Tý", "Bắc Hà", "Tam Đảo", "Mẫu Sơn", "Sìn Hồ", "Tà Xùa", "Mộc Châu", "Đồng Văn",
                   "Mèo Vạc", "Quản Bạ", "Mù Cang Chải", "Hoàng Su Phì", "Bà Nà", "Bạch Mã", "Măng Đen", "Đà Lạt", "Lâm Đồng"}


# Từ khóa trong tên nơi chơi -> loại nơi, để gợi ý đồ cần mang; dấu ^ là phải đứng đầu tên
PACK_KINDS = {
    "bien": "biển|^bãi|^hòn|^vịnh|lặn|câu mực", "leo": "fansipan|núi|^đỉnh|leo|trekking|^đồi|hang múa|ngũ hành sơn|mẫu sơn",
    "deo": "đèo|^dốc|cổng trời|cao nguyên đá", "thac": "^thác|^suối", "hang": "^hang|^động|bích động|địa đạo",
    "rung": "vườn quốc gia|rừng|khu bảo tồn",
    "song": "chợ nổi|sông|tràng an|tam cốc|kênh|^cù lao|^cồn|chèo|chèo thuyền|đi xuồng|kayak|^đầm|hẻm tu sản",
    "chua": "^chùa|^đền|^đình|^lăng|^nhà thờ|^tòa thánh|^thiền viện|^phủ|^tháp|thánh địa|văn miếu",
    "cho": "chợ|phố cổ|phố đi bộ", "cat": "đồi cát|trượt cát",
    "canh": "ruộng bậc thang|săn mây|đồi chè|^bản|^làng|cao nguyên|thung lũng|cánh đồng|vườn hoa",
}
PACK_NOT_KIND = {"bien": "biển hồ|bãi đá", "leo": "đồi cát", "chua": "lăng cô", "cho": "chợ nổi"}


def pack_kinds(name):
    return [kind for kind, words in PACK_KINDS.items()
            if _has_any(name, words) and not (kind in PACK_NOT_KIND and _has_any(name, PACK_NOT_KIND[kind]))]


def famous_sights(places):
    """Những nơi nổi tiếng nhất quanh từng nơi đến: {tên nơi đến: [tên điểm]}."""
    modified = os.path.getmtime(POSITION_FILE) if os.path.exists(POSITION_FILE) else 0
    found = {}
    for town, point in dict.fromkeys(places.values()):
        try:
            sights = plan_candidates(tuple(point), modified)[0]
        except ValueError:  # thiếu tệp vị trí
            sights = []
        near = [s for s in sights if s["rank"] <= 32 and distance_km(point, s["point"]) <= 45]
        found[town] = [s["name"] for s in sorted(near, key=lambda s: s["rank"])[:8]]
    return found


def _pack_days(days):
    text = ", ".join(f"{date.fromisoformat(day):%d/%m}" for day in days[:3])
    return f"ngày {text}" + (" và vài ngày khác" if len(days) > 3 else "")


def _wet_day(row):
    return (row.get("precipitation_probability_max") or 0) >= 50 or (row.get("precipitation_sum") or 0) >= 1


def packing_suggestions(trip, days, weather):
    """Món nên mang của chuyến đi: [{"name", "group", "count", "why"}]."""
    items = []

    def add(group, name, why="", count=""):
        items.append({"group": group, "name": name, "why": why, "count": count})

    here = "Theo chuyến này"
    places = weather_places(trip, days)
    towns = {name for name, _ in places.values()}
    points = [point for _, point in places.values()]
    why_of = {}  # loại nơi -> lý do: nơi có trong lịch xét trước, rồi tới nơi nổi tiếng ở điểm đến
    for day in days:
        for activity in trip["schedule"].get(day) or []:
            if activity.get("category") == "food":
                continue
            name = str(activity.get("name", ""))
            for kind in pack_kinds(name):
                why_of.setdefault(kind, f"lịch có {name}")
            point = activity_position(activity)
            if point:
                points.append(point)
    for town, sights in famous_sights(places).items():
        for name in sights:
            for kind in pack_kinds(name):
                why_of.setdefault(kind, f"quanh {town} có {name}")

    # ---------- Thời tiết ----------
    lows = [(row["temperature_2m_min"], kind) for kind, row in weather.values()]
    highs = [row["temperature_2m_max"] for _, row in weather.values()]
    wet = [day for day in days if day in weather and weather[day][0] == "forecast"
           and _wet_day(weather[day][1])]
    often_wet = any(kind == "usual" and row["rainy"] >= .3 for kind, row in weather.values())
    if wet:
        add(here, "Áo mưa hoặc ô gấp", f"dự báo có mưa {_pack_days(wet)}")
    elif often_wet:
        add(here, "Áo mưa hoặc ô gấp", "dịp này mọi năm hay có mưa")
    if lows:
        low, kind = min(lows)
        why = f"dự báo có lúc {low:.0f}°C" if kind == "forecast" else f"dịp này mọi năm khoảng {low:.0f}°C lúc lạnh nhất"
        if low < 16:
            add(here, "Áo ấm và áo giữ nhiệt", why)
        elif low < 21:
            add(here, "Áo khoác mỏng", why)
        if low < 11:
            add(here, "Khăn quàng, găng tay, mũ len", why)
    else:
        month = date.fromisoformat(days[0]).month
        north_cold = month in (11, 12, 1, 2, 3) and any(point[0] > 16.3 for point in points)
        if towns & PACK_COOL_TOWNS or north_cold:
            add(here, "Áo ấm và áo giữ nhiệt", "nơi này mùa này có thể lạnh")
    if not weather:
        add(here, "Áo mưa hoặc ô gấp", "chưa xem được thời tiết nên mang cho chắc")

    # ---------- Nơi chơi ----------
    town = next((name for name, _ in places.values() if name in PACK_BEACH_TOWNS), None)
    sea = why_of.get("bien") or (f"{town} có biển" if town else "")
    warm = not highs or max(highs) >= 25
    if sea and warm:
        add(here, "Đồ bơi và khăn nhanh khô", sea)
        add(here, "Dép đi nước", sea)
        add(here, "Túi chống nước cho điện thoại", sea)
    if (sea and warm) or (highs and max(highs) >= 28):
        add(here, "Kem chống nắng, mũ, kính râm",
            f"có ngày nóng {max(highs):.0f}°C" if highs and max(highs) >= 28 else "đi biển dễ bắt nắng")

    def first(*wanted):
        return next((why_of[kind] for kind in wanted if kind in why_of), "")

    for name, why in (
            ("Giày đi bộ chống trơn", first("leo", "thac", "hang", "rung")),
            ("Đèn pin nhỏ", first("hang")),
            ("Thuốc chống muỗi và côn trùng", first("rung", "song", "thac")),
            ("Áo có tay, quần hoặc váy qua gối", first("chua")),
            ("Khăn che mặt chắn cát", first("cat")),
            ("Máy ảnh", first("canh")),
            ("Túi vải để đi chợ, mua quà", first("cho"))):
        if why:
            add(here, name, why)

    # ---------- Đi lại ----------
    slots = trip_tickets(trip)
    fly = any("flight" in slot for slot in slots)
    if any(_island(point) is not None for point in points):
        add(here, "Thuốc say tàu xe", "nơi này có thể phải đi tàu")
    elif any("bus" in slot for slot in slots):
        add(here, "Thuốc say tàu xe", "chuyến này đi xe khách")
    elif "deo" in why_of:
        add(here, "Thuốc say tàu xe", f"đường đèo, {why_of['deo']}")
    if any("bus" in slot for slot in slots):
        add(here, "Gối cổ, bịt mắt", "chuyến này đi xe khách")

    # ---------- Món chuyến nào cũng cần ----------
    papers = "Giấy tờ và tiền"
    add(papers, "Căn cước hoặc hộ chiếu", "bản chính, cần khi lên máy bay và nhận phòng" if fly else "cần khi nhận phòng")
    if int(trip.get("members", 1) or 1) > 1:
        add(papers, "Giấy khai sinh của trẻ", "nếu có trẻ dưới 14 tuổi đi cùng")
    add(papers, "Vé, mã đặt phòng", "chụp lại để mất mạng vẫn xem được")
    add(papers, "Tiền mặt và thẻ ngân hàng")
    add(papers, "Bằng lái xe", "nếu tự lái hoặc thuê xe máy")
    add(papers, "Thẻ bảo hiểm y tế")

    sets = min(len(days), 5)
    add("Quần áo", "Quần áo", "đi dài ngày thì giặt giữa chừng" if len(days) > sets else "", f"{sets} bộ mỗi người")
    add("Quần áo", "Đồ lót và tất", "", f"{min(len(days) + 1, 7)} bộ mỗi người")
    add("Quần áo", "Đồ ngủ")
    add("Quần áo", "Giày hoặc dép đi thoải mái")

    for name in ("Bàn chải và kem đánh răng", "Sữa tắm, dầu gội gói nhỏ", "Khăn mặt", "Đồ dùng cá nhân khác"):
        add("Vệ sinh cá nhân", name, "băng vệ sinh, dao cạo, mỹ phẩm, kính áp tròng" if name.startswith("Đồ dùng") else "")
    add("Thuốc và sức khỏe", "Thuốc đang uống hằng ngày", "nếu có, mang dư vài ngày")
    add("Thuốc và sức khỏe", "Thuốc hạ sốt, đau bụng, dị ứng")
    add("Thuốc và sức khỏe", "Băng cá nhân")
    add("Thuốc và sức khỏe", "Khẩu trang, nước rửa tay")
    add("Đồ điện tử", "Điện thoại và dây sạc")
    add("Đồ điện tử", "Sạc dự phòng",
        "đi máy bay: để trong hành lý xách tay, tối đa 2 cục, mỗi cục không quá 100Wh" if fly else "")
    add("Đồ điện tử", "Tai nghe")
    add("Đồ lặt vặt", "Bình nước")
    add("Đồ lặt vặt", "Balo hoặc túi nhỏ đi chơi trong ngày")
    add("Đồ lặt vặt", "Túi đựng quần áo bẩn")
    return items


def packing_marks(trip):
    marks = trip.get("packing_marks")
    return {name: mark for name, mark in marks.items() if isinstance(mark, dict)} if isinstance(marks, dict) else {}


def own_packing(trip):
    """Tên các món người dùng tự thêm."""
    saved = trip.get("packing")
    return [item["name"] for item in saved if isinstance(item, dict) and isinstance(item.get("name"), str)
            and item["name"]] if isinstance(saved, list) else []


def packing_list(trip, days, weather):
    """(các món cần mang, tên các món đã bỏ). Mỗi món có thêm "done"."""
    marks = packing_marks(trip)
    items = [{"group": PACK_OWN, "name": name, "why": "", "count": ""} for name in own_packing(trip)]
    own = {item["name"] for item in items}
    items += [item for item in packing_suggestions(trip, days, weather) if item["name"] not in own]
    # Món đã xếp rồi thì vẫn giữ, dù thời tiết hay lịch đổi làm nó không còn được gợi ý
    known = {item["name"] for item in items}
    items += [{"group": mark["group"], "name": name, "why": "", "count": ""} for name, mark in marks.items()
              if name not in known and mark.get("done") and mark.get("group") in PACK_GROUPS and mark["group"] != PACK_OWN]
    for item in items:
        item["done"] = bool(marks.get(item["name"], {}).get("done"))
    hidden = [name for name, mark in marks.items() if mark.get("hidden")]
    items = [item for item in items if item["name"] not in hidden]
    order = list(PACK_GROUPS)
    return sorted(items, key=lambda item: order.index(item["group"])), hidden


def _change_packing(trip_id, change):
    """Sửa danh sách trên dữ liệu mới nhất rồi lưu."""
    data = load_data()
    trip = next((t for t in data["trips"] if t["id"] == trip_id), None)
    if trip:
        trip["packing_marks"] = packing_marks(trip)
        change(trip)
        save_data(data)


def _tick_packing(trip_id, name, group, key):
    done = bool(st.session_state.get(key))

    def change(trip):
        trip["packing_marks"][name] = {"group": group, "done": done, "hidden": False}
    _change_packing(trip_id, change)


def _hide_packing(trip_id, groups, key):
    chosen = set(st.session_state.get(key) or [])

    def change(trip):
        own, marks = own_packing(trip), trip["packing_marks"]
        # Món tự thêm thì xóa hẳn; món gợi ý thì chỉ ẩn, để còn lấy lại được
        trip["packing"] = [{"name": name} for name in own if name not in chosen]
        for name in list(marks):
            if marks[name].get("hidden") and name not in chosen or name in own and name in chosen:
                del marks[name]
        for name in chosen - set(own) - set(marks) | {n for n in chosen & set(marks) if not marks[n].get("hidden")}:
            marks[name] = {"group": groups.get(name, "Đồ lặt vặt"), "done": False, "hidden": True}
    _change_packing(trip_id, change)


def _add_packing(trip_id, shown, hidden, key):
    typed = str(st.session_state.get(key) or "")
    names = list(dict.fromkeys(" ".join(part.split())[:80] for part in re.split(r"[,;\n]", typed) if part.strip()))
    if not names:
        st.session_state.packing_note = ("warning", "Bạn gõ tên món cần thêm trước nhé.")
        return
    visible = {name.casefold() for name in shown}
    away = {name.casefold(): name for name in hidden}
    added, old, full = [], [], []

    def change(trip):
        own = own_packing(trip)
        for name in names:
            if name.casefold() in visible:
                old.append(name)
            elif name.casefold() in away:
                trip["packing_marks"].pop(away[name.casefold()], None)  # món gợi ý đã bỏ: lấy lại
                added.append(name)
            elif len(own) >= PACK_MAX_OWN:
                full.append(name)
            else:
                own.append(name)
                visible.add(name.casefold())
                added.append(name)
        trip["packing"] = [{"name": name} for name in own]
    _change_packing(trip_id, change)
    said = []
    if added:
        said.append(f"Đã thêm: {', '.join(added)}.")
    if old:
        said.append(f"Đã có sẵn trong danh sách: {', '.join(old)}.")
    if full:
        said.append(f"Mỗi chuyến chỉ thêm được {PACK_MAX_OWN} món.")
    st.session_state.packing_note = ("success" if added else "info", " ".join(said))


def _plain(text):
    """Để tên món người dùng gõ không bị hiểu thành Markdown."""
    return re.sub(r"([\\`*_{}\[\]()#+.!|$:~<>-])", r"\\\1", str(text))


def page_packing(data):
    hero("nui", "Đồ mang đi", "Gợi ý sẵn theo thời tiết và điểm nổi tiếng ở nơi bạn đến. Thêm món của mình, xếp xong món nào thì đánh dấu món đó.", page="packing")
    guest_notice()
    if not data.get("trips"):
        st.info("Chưa có chuyến đi. Bạn tạo chuyến đi trước, ứng dụng sẽ gợi ý đồ cần mang.")
        st.button("➕ Tạo chuyến đi mới", type="primary", on_click=go_to_trips)
        return

    names = {t["id"]: f"{t['name']} ({t['destination']})" for t in data["trips"]}
    coming = sorted((t for t in data["trips"] if trip_status(t) != "Đã kết thúc"), key=lambda t: t["start_date"])
    trip_id = st.selectbox("✈️ Chọn chuyến đi", list(names), format_func=names.get, key="packing_trip_select",
                           index=list(names).index(coming[0]["id"]) if coming else 0)
    trip = next(t for t in data["trips"] if t["id"] == trip_id)
    days = get_trip_days(trip)
    if not days:
        st.warning("Chuyến đi chưa có ngày hợp lệ.")
        return
    if not isinstance(trip.get("schedule"), dict):
        trip["schedule"] = {}
    for day in days:
        if not isinstance(trip["schedule"].get(day), list):
            trip["schedule"][day] = []

    places = weather_places(trip, days)
    weather, failed = fetch_weather(places) if places and days[-1] >= str(date.today()) else ({}, False)
    items, hidden = packing_list(trip, days, weather)
    done = sum(item["done"] for item in items)

    stats = [("Đã xếp", f"{done}/{len(items)} món"), ("Số ngày", len(days)), ("Thành viên", f"{int(trip.get('members', 1) or 1)} người")]
    if weather:
        rows = [row for _, row in weather.values()]
        stats.append(("Nhiệt độ", f"{min(r['temperature_2m_min'] for r in rows):.0f}–{max(r['temperature_2m_max'] for r in rows):.0f}°C"))
    stats_strip(stats)
    if items:
        st.progress(done / len(items))
    if items and done == len(items):
        st.success("Đã xếp đủ đồ. Chúc bạn đi vui!")
    if failed:
        st.warning("Chưa xem được thời tiết nên gợi ý có thể thiếu. Bạn mở lại trang này sau ít phút nhé.")
    elif not places:
        st.info("Chưa biết chuyến này đi đâu nên chỉ gợi ý được món cơ bản. Hãy sửa điểm đến thành tên tỉnh hoặc nơi du lịch.")

    # ==================== CĂN CỨ GỢI Ý ====================
    facts = [f"<b>Nổi tiếng quanh {html.escape(town)}:</b> {html.escape(', '.join(sights[:5]))}."
             for town, sights in famous_sights(places).items() if sights]
    for kind, lead in (("forecast", "Dự báo"), ("usual", "Mọi năm dịp này")):
        rows = {day: row for day, (how, row) in weather.items() if how == kind}
        if not rows:
            continue
        low = min(row["temperature_2m_min"] for row in rows.values())
        high = max(row["temperature_2m_max"] for row in rows.values())
        wet = [day for day in days if day in rows and _wet_day(rows[day])]
        rain = (f"có mưa {_pack_days(wet)}" if wet else "ít khả năng mưa") if kind == "forecast" else \
            f"khoảng {sum(row['rainy'] for row in rows.values()) / len(rows) * 10:.0f}/10 ngày có mưa"
        facts.append(f"<b>{lead}</b> {_pack_days(sorted(rows))}: {low:.0f}–{high:.0f}°C, {rain}.")
    if facts:
        show_html('<div class="addr-tip"><div class="l">Gợi ý dựa vào</div>'
                  + "".join(f'<div class="v">{fact}</div>' for fact in facts) + "</div>")

    # ==================== TỰ THÊM ====================
    section_title("Thêm món của bạn")
    key = f"packing_new_{trip_id}"
    with st.form("add_packing", clear_on_submit=True):
        c1, c2 = st.columns([4, 1], vertical_alignment="bottom")
        c1.text_input("Tên món", key=key, placeholder="VD: đồ ăn vặt, bài tây, loa nhỏ",
                      help="Thêm nhiều món một lúc thì cách nhau bằng dấu phẩy.")
        c2.form_submit_button("➕ Thêm", type="primary", use_container_width=True, on_click=_add_packing,
                              args=(trip_id, [item["name"] for item in items], hidden, key))
    if "packing_note" in st.session_state:
        kind, note = st.session_state.pop("packing_note")
        getattr(st, kind)(_plain(note))

    # ==================== DANH SÁCH ====================
    section_title("Danh sách đồ")
    groups = [(group, [item for item in items if item["group"] == group]) for group in PACK_GROUPS]
    groups = [(group, mine) for group, mine in groups if mine]
    # Chia vào hai cột sao cho cao gần bằng nhau
    sides, heights = ([], []), [0, 0]
    for group, mine in groups:
        side = heights.index(min(heights))
        sides[side].append((group, mine))
        heights[side] += len(mine) + 2
    for col, side in zip(st.columns(2), sides):
        with col:
            for group, mine in side:
                with st.container(border=True, key=f"pack_group_{list(PACK_GROUPS).index(group)}"):
                    show_html(f'<div class="pack-head"><b>{PACK_GROUPS[group]} {group}</b>'
                              f'<span>{sum(item["done"] for item in mine)}/{len(mine)}</span></div>')
                    for item in mine:
                        tick = f"pack_{trip_id}_{hashlib.md5(item['name'].encode()).hexdigest()[:12]}"
                        st.session_state[tick] = item["done"]
                        more = "; ".join(part for part in (item["count"], item["why"]) if part)
                        st.checkbox(_plain(item["name"]) + (f" :gray[({_plain(more)})]" if more else ""), key=tick,
                                    on_change=_tick_packing, args=(trip_id, item["name"], group, tick))

    key = f"packing_hidden_{trip_id}"
    st.session_state[key] = hidden
    st.multiselect("Món không cần mang", [item["name"] for item in items] + hidden, key=key,
                   placeholder="Chọn món muốn bỏ khỏi danh sách", on_change=_hide_packing,
                   args=(trip_id, {item["name"]: item["group"] for item in items}, key),
                   help="Món gợi ý đã bỏ nằm ở đây, bấm dấu x để lấy lại. Món bạn tự thêm thì bị xóa hẳn.")
    st.caption("Danh sách này cũng nằm ở cuối file PDF lịch trình. Gợi ý tự đổi theo dự báo thời tiết và hoạt động trong lịch.")
    st.button("📅 Đến trang Lập lịch trình để tải PDF", on_click=go_to_schedule, args=(trip_id,))


# ==================== CON DẤU HỘ CHIẾU ====================
# Mỗi tỉnh/thành một hình riêng, vẽ trong khung 100 x 100. Chữ "MUC" được thay bằng màu mực của con dấu,
# chữ "GIAY" là màu giấy (chỗ khoét trắng).

def _quanh(shape, count, start=0):
    """Lặp lại một hình quanh tâm (50, 50), dùng để vẽ hoa."""
    return "".join(f'<g transform="rotate({start + 360 / count * i:.1f} 50 50)">{shape}</g>' for i in range(count))


def _net(d, width=3):
    """Nét vẽ không tô."""
    return f'<path d="{d}" fill="none" stroke="MUC" stroke-width="{width}" stroke-linecap="round" stroke-linejoin="round"/>'


def _khoet(d, width=2.2):
    """Nét khoét trắng trên phần đã tô."""
    return f'<path d="{d}" fill="none" stroke="GIAY" stroke-width="{width}" stroke-linecap="round" stroke-linejoin="round"/>'


def _to(d, color="MUC"):
    return f'<path d="{d}" fill="{color}"/>'


_SONG = _net("M14 84q6-5 12 0t12 0 12 0 12 0 12 0 12 0", 2.6) + _net("M26 92q6-5 12 0t12 0 12 0 12 0", 2.6)

# tỉnh/thành: (tên hình, nét vẽ)
STAMP_ART = {
    "Hà Nội": ("Khuê Văn Các",
        _to("M20 36q14-3 18-14h24q4 11 18 14l-3 5H23zM30 20q8-2 10-8h20q2 6 10 8l-2 3H32z") + _to("M27 42h46v26H27z")
        + '<circle cx="50" cy="55" r="9.5" fill="GIAY"/>' + _net("M50 46v18M41 55h18M44 49l12 12M56 49L44 61", 1.6)
        + _to("M28 70h9v20h-9zM63 70h9v20h-9zM22 90h56v4H22zM24 68h52v4H24z")),
    "Hải Phòng": ("Hoa phượng đỏ",
        _quanh(_to("M50 46C40 34 36 22 42 14q4-5 8 0 4-5 8 0c6 8 2 20-8 32z"), 5)
        + _quanh(_khoet("M50 40V24", 1.8), 5) + _quanh(_net("M50 50Q52 40 57 34", 1.8) + '<circle cx="57" cy="33" r="2.4" fill="GIAY" stroke="MUC" stroke-width="1.4"/>', 5, 36)
        + '<circle cx="50" cy="50" r="6" fill="GIAY" stroke="MUC" stroke-width="2.4"/>'),
    "Tuyên Quang": ("Cột cờ Lũng Cú",
        _to("M50 8h2.6v24H50z") + _to("M53 9q9-4 16 0t14 0v17q-7 4-14 0t-16 0z")
        + _to("M68 12.5l1.5 3.9h4.1l-3.3 2.5 1.2 4-3.5-2.4-3.5 2.4 1.2-4-3.3-2.5h4.1z", "GIAY")
        + _to("M44 34h14l3 34H41z") + _khoet("M43 42h16M42.5 50h17M42 58h18", 1.8) + _to("M38 68h26v5H38z")
        + _to("M8 92l18-16 8 5 10-6h14l12 6 8-7 16 18z")),
    "Lào Cai": ("Fansipan và ruộng bậc thang",
        _to("M12 60L36 24l9 12 11-18 32 42z") + _to("M36 24l-7 11 6 4 4-4 5 2zM56 18l-8 13 6 5 5-6 7 4z", "GIAY")
        + _net("M10 68q20-9 40 0t40 0M13 76q18-8 37 0t37 0M19 84q16-7 31 0t31 0M28 92q11-5 22 0t22 0", 3)),
    "Thái Nguyên": ("Búp chè Tân Cương",
        _net("M50 94V48", 3.4) + _to("M50 50C42 38 42 20 50 8c8 12 8 30 0 42z") + _khoet("M50 44V20", 1.8)
        + _to("M49 66C32 64 20 52 16 34c18 2 31 13 33 32zM51 72c17-2 29-14 33-32-18 2-31 13-33 32z")
        + _khoet("M44 60Q34 46 24 40M56 66q10-14 20-20", 1.8)
        + _to("M49 88c-12 0-21-6-26-17 13-1 22 5 26 17zM51 92c11 0 19-5 24-15-12-1-20 4-24 15z")),
    "Phú Thọ": ("Trống đồng Hùng Vương",
        '<circle cx="50" cy="50" r="42" fill="none" stroke="MUC" stroke-width="3"/>'
        '<circle cx="50" cy="50" r="36" fill="none" stroke="MUC" stroke-width="4.5" stroke-dasharray="2.4 2.4"/>'
        + _quanh(_to("M46 24q3-5 8-4l5-3-3 5q3 1 6 5-7-2-9 1-4 1-7-4z"), 8)
        + '<circle cx="50" cy="50" r="20" fill="none" stroke="MUC" stroke-width="2"/>'
        + _quanh(_to("M46.5 45L50 32l3.5 13z"), 12) + '<circle cx="50" cy="50" r="7" fill="MUC"/>'),
    "Bắc Ninh": ("Nón quai thao",
        _net("M20 40Q22 66 40 72M80 40Q78 66 60 72", 2.6)
        + '<ellipse cx="50" cy="32" rx="43" ry="24" fill="MUC"/>'
        + _khoet("M50 25V10M41 27L22 15M59 27L78 15M38 32H9M62 32h29M41 37L22 49M59 37l19 12M50 39v15", 1.5)
        + '<ellipse cx="50" cy="32" rx="37" ry="19" fill="none" stroke="GIAY" stroke-width="1.6"/><ellipse cx="50" cy="32" rx="12" ry="7" fill="MUC" stroke="GIAY" stroke-width="2"/>'
        + _to("M36 70h9l3 24H31zM55 70h9l5 24H52z") + _khoet("M37 77l-2 15M40.500 77v15M43.500 77l1 15M56.500 77l-1 15M59.500 77v15M63 77l2 15", 1.4)),
    "Quảng Ninh": ("Vịnh Hạ Long",
        _to("M10 76q-1-26 7-40 6-9 12 0 6 10 6 40zM66 76q0-34 8-44 6-7 11 3 6 13 5 41z") + _khoet("M18 44l3 12M25 46l-2 16M75 42l3 12M82 46l-2 16", 1.8)
        + _to("M49 30q-12 10-12 34h12zM52 24q15 14 13 40H52z") + _khoet("M41 50h8M39 57h10M52 42h10M52 50h12M52 57h13", 1.8)
        + _to("M34 67h34l-5 9H39z") + _SONG),
    "Ninh Bình": ("Đò Tràng An",
        _to("M8 66Q10 30 28 20q8-5 14 4 5-11 16-9 20 6 34 51H72Q70 46 54 46T36 66z") + _khoet("M22 36l-4 16M34 28l-2 12M62 26l5 14M76 42l5 14", 1.8)
        + _to("M30 76h42q-5 9-12 9H42q-8 0-12-9z") + _to("M49 60h6l3 16H46z") + _to("M43 60l9-8 9 8z") + _net("M58 66l14 18", 2.2) + _net("M12 92q6-4 12 0t12 0 12 0 12 0 12 0 12 0", 2.4)),
    "Hưng Yên": ("Nhãn lồng",
        _net("M50 8Q46 24 50 38M49 22Q36 26 32 40M50 24q14 4 18 16", 2.6)
        + _to("M52 14q16-10 32 2-16 9-32-2zM47 14Q32 4 18 14q14 10 29 0z") + _khoet("M56 14h22M43 14H24", 1.6)
        + "".join(f'<circle cx="{x}" cy="{y}" r="10.4" fill="MUC" stroke="GIAY" stroke-width="2"/><path d="M{x - 5} {y - 1}q1-5 5-6" fill="none" stroke="GIAY" stroke-width="1.8" stroke-linecap="round"/>'
                  for x, y in ((31, 47), (50, 44), (69, 47), (40, 62), (60, 62), (30, 76), (50, 79), (70, 76)))),
    "Cao Bằng": ("Thác Bản Giốc",
        _to("M6 40Q14 20 26 26q8-12 18-3 10-13 22-1 14-6 28 18z") + _to("M12 44h76l-5 30H17z")
        + _khoet("M22 47v24M29 47v15M36 47v26M43 47v18M50 47v26M57 47v16M64 47v26M71 47v18M78 47v23", 3.2) + _SONG),
    "Lạng Sơn": ("Hoa hồi xứ Lạng",
        _quanh(_to("M50 48C42 38 43 22 50 7c7 15 8 31 0 41z") + '<ellipse cx="50" cy="28" rx="2.6" ry="7" fill="GIAY"/><circle cx="50" cy="28" r="1.9" fill="MUC"/>', 8)
        + '<circle cx="50" cy="50" r="5.5" fill="GIAY" stroke="MUC" stroke-width="2.6"/>'),
    "Điện Biên": ("Hoa ban",
        _quanh(_to("M50 48C36 38 33 20 43 11q7-5 14 0c10 9 7 27-7 37z") + _khoet("M50 42V18M50 34l-6-10M50 34l6-10", 1.6), 5)
        + _quanh(_net("M50 50q1-9-3-15", 1.8) + '<circle cx="47" cy="34" r="2" fill="MUC"/>', 5, 36) + '<circle cx="50" cy="50" r="4.5" fill="MUC"/>'),
    "Lai Châu": ("Biển mây Pu Ta Leng",
        '<circle cx="70" cy="24" r="10" fill="MUC"/>' + _to("M10 66L38 22l12 18 8-10 32 36z") + _khoet("M38 32l-10 18M50 48l-6 10M58 40l8 14", 2)
        + _to("M8 72q2-10 13-8 5-9 15-4 8-8 17 0 10-5 14 4 12-3 17 8 8 0 7 7H12q-7-2-4-7z", "GIAY")
        + _net("M10 74q2-10 12-8 5-8 14-4 8-7 16 0 10-4 14 5 11-3 16 7M22 84q5-6 12-2 8-6 15 0 9-5 15 2 7-1 11 4M36 93h28", 2.8)),
    "Sơn La": ("Mận hậu Mộc Châu",
        _net("M50 34Q50 18 60 8M50 34Q40 22 32 20", 2.8) + _to("M58 14q14-10 28 0-14 11-28 0z") + _khoet("M63 14h17", 1.6)
        + '<circle cx="34" cy="58" r="22" fill="MUC"/><circle cx="66" cy="62" r="22" fill="MUC" stroke="GIAY" stroke-width="2.4"/>'
        + _khoet("M66 42q-9 18-1 38M34 38q-8 14-3 32M54 60q1-8 6-11M21 56q1-8 6-11", 2)),
    "Thanh Hóa": ("Thành nhà Hồ",
        _to("M8 38h84v46H8z") + _to("M16 84V66q0-11 9-11t9 11v18zM39 84V60q0-13 11-13t11 13v24zM66 84V66q0-11 9-11t9 11v18z", "GIAY")
        + _khoet("M8 46h28M64 46h28M22 38v8M36 38v6M64 38v6M78 38v8M36 54v10M64 54v10", 1.6)
        + _to("M34 38v-9h32v9zM26 29q9-2 12-11h24q3 9 12 11z") + _to("M6 84h88v5H6z")),
    "Nghệ An": ("Sen làng Sen",
        _to("M50 14c12 12 15 32 0 52-15-20-12-40 0-52z") + _to("M33 24c10 4 15 22 14 42C30 56 25 38 33 24zM67 24c-10 4-15 22-14 42 17-10 22-28 14-42z")
        + _to("M15 38c14 0 25 12 30 30C28 68 15 56 15 38zM85 38c-14 0-25 12-30 30 17 0 30-12 30-30z")
        + _khoet("M50 24v32M36 34q4 12 7 24M64 34q-4 12-7 24M23 45q10 6 16 17M77 45q-10 6-16 17", 1.7)
        + _to("M10 78q40-14 80 0-40 14-80 0z") + _khoet("M50 74v8M50 78H24M50 78h26", 1.5)),
    "Hà Tĩnh": ("Bưởi Phúc Trạch",
        '<circle cx="50" cy="52" r="40" fill="MUC"/><circle cx="50" cy="52" r="33.5" fill="GIAY"/><g transform="translate(0 2)">'
        + _quanh(_to("M50 46L40 24q10-9 20 0z") + _khoet("M50 40V26M46.5 34l-2-7M53.5 34l2-7", 1.3), 9) + "</g>"
        + _to("M50 12Q56 2 72 5 68 16 50 13z")),
    "Quảng Trị": ("Động Phong Nha",
        _to("M6 84Q4 34 34 18q16-9 32 0 30 16 28 66z") + _to("M20 78q0-30 12-38l4 14 4-20 5 14 6-18 5 20 5-14 4 16 4-14q12 8 11 40z", "GIAY")
        + _to("M34 70h32q-4 7-10 7H44q-6 0-10-7z") + _to("M48 58h5l2 12h-9z") + _to("M44 58l6.5-5 6.5 5z") + _net("M24 88q6-4 12 0t12 0 12 0 12 0", 2.4)),
    "Huế": ("Tháp Thiên Mụ",
        _to("M49 4h2v8h-2zM43 18l7-8 7 8z")
        + "".join(_to(f"M{50 - 6 - i * 2.4:.1f} {20 + i * 10}h{12 + i * 4.8:.1f}v7h-{12 + i * 4.8:.1f}zM{50 - 9 - i * 2.4:.1f} {27.2 + i * 10:.1f}h{18 + i * 4.8:.1f}l-2 2.2h-{14 + i * 4.8:.1f}z")
                  + _to(f"M48.2 {21.5 + i * 10}h3.6v4h-3.6z", "GIAY") for i in range(7))
        + _to("M18 90h64v4H18z")),
    "Đà Nẵng": ("Đèn lồng Hội An",
        _net("M50 4v10", 2.6) + _to("M40 14h20v6H40z") + _to("M50 21c26 0 34 12 34 22S74 65 50 65 16 53 16 43s8-22 34-22z")
        + _khoet("M50 22v42M38 23q-12 20 0 40M62 23q12 20 0 40M27 27q-14 16 0 32M73 27q14 16 0 32", 1.8) + _to("M40 66h20v6H40z")
        + _net("M43 74v14M50 74v20M57 74v14", 2.6)),
    "Quảng Ngãi": ("Tỏi Lý Sơn",
        _to("M46 6q4-3 8 0-2 18 5 25 25 11 25 33c0 18-18 26-34 26s-34-8-34-26c0-22 21-28 25-33 7-9 6-16 5-25z")
        + _khoet("M50 34Q34 54 44 86M50 34q16 20 6 52M46 34Q22 46 26 76M54 34q24 12 20 42", 2) + _net("M38 92l-3 4M46 93l-1 4M54 93l1 4M62 92l3 4", 2)),
    "Gia Lai": ("Nhà rông Tây Nguyên",
        _to("M50 4q8 26 28 54H22Q42 30 50 4z") + _khoet("M41 34h18M37 42h26M32 50h36M45 26h10", 1.7) + _net("M50 4l-5-3M50 4l5-3", 2)
        + _to("M28 60h44v14H28z") + _to("M45 63h10v11H45z", "GIAY") + _to("M20 74h60v4H20zM26 78h4v14h-4zM38 78h4v14h-4zM58 78h4v14h-4zM70 78h4v14h-4z")
        + _net("M46 78l-3 14M54 78l3 14M45 83h10M44 88h12", 1.8)),
    "Khánh Hòa": ("Tháp Bà Ponagar",
        _to("M50 6q5 6 5 12h-10q0-6 5-12zM41 18h18l2 10H39zM36 28h28l2 11H34zM30 39h40v6H30zM32 45h36v40H32z")
        + _to("M44 85V66q0-9 6-13 6 4 6 13v19z", "GIAY") + _khoet("M37 49v32M63 49v32M42 22h16M39 33h22", 1.7)
        + _to("M14 62q0-7 5-11 5 4 5 11v23H14zM76 62q0-7 5-11 5 4 5 11v23H76zM8 85h84v5H8z")),
    "Lâm Đồng": ("Hoa dã quỳ Đà Lạt",
        _quanh(_to("M50 44C43 34 43 18 50 7c7 11 7 27 0 37z") + _khoet("M50 34V16", 1.4), 12)
        + '<circle cx="50" cy="50" r="13" fill="MUC" stroke="GIAY" stroke-width="2.4"/>'
        + _quanh('<circle cx="50" cy="42" r="1.6" fill="GIAY"/>', 9) + _quanh('<circle cx="50" cy="46" r="1.4" fill="GIAY"/>', 5)),
    "Đắk Lắk": ("Voi Buôn Đôn",
        _to("M20 46q4-18 28-18 10 0 16 3 4-9 14-9 13 1 14 15 1 8-1 20-1 12-7 12-5 0-5-5h4q2-3 1-13-1-4-4-5-2 6-9 7l1 31H61l-1-18q-10 4-20 1l-1 17H27l-2-20q-5 5-6 13l-4-1q0-15 5-31z")
        + _khoet("M66 32q-6 9 2 17 7-1 9-8", 2) + '<circle cx="82" cy="33" r="1.9" fill="GIAY"/>' + _to("M80 46q8 4 14 0-6 9-14 4z")
        + _to("M34 28h20l3 8H31z") + _khoet("M31 36h26", 1.6)),
    "Hồ Chí Minh": ("Chợ Bến Thành",
        _to("M50 6l12 12H38zM40 19h20v30H40z") + '<circle cx="50" cy="32" r="7.6" fill="GIAY"/>' + _net("M50 27v5h4", 2)
        + _to("M36 49h28v4H36zM6 62l10-9h68l10 9zM10 63h80v25H10z") + _to("M41 88V74q0-8 9-8t9 8v14zM16 70h7v8h-7zM28 70h7v8h-7zM65 70h7v8h-7zM77 70h7v8h-7z", "GIAY") + _to("M6 88h88v4H6z")),
    "Cần Thơ": ("Chợ nổi Cái Răng",
        _net("M66 62V8", 2.6) + _to("M62 12q-9 3-7 12 8 0 8-10zM68 20q10 0 11 9-9 2-11-7zM62 30q-10 1-10 10 9 2 11-7z")
        + _to("M28 50q10-14 28 0v14H28z") + _khoet("M35 47v16M42 44v18M49 46v17", 1.7) + _to("M6 62q16 6 38 5 26 0 50-9-4 21-20 21H26Q11 79 6 62z")
        + '<circle cx="82" cy="62" r="2.4" fill="GIAY"/>' + _to("M18 62a5 5 0 0110-1zM70 61a5 5 0 0110-3z") + _SONG),
    "Đồng Nai": ("Cây cổ thụ Nam Cát Tiên",
        _to("M50 6q12-3 16 7 13-1 14 11 10 6 3 16-4 9-16 6-7 7-17 2-10 5-17-2-12 3-16-6-7-10 3-16 1-12 14-11 4-10 16-7z")
        + _khoet("M34 24q4-6 10-5M58 20q6 0 8 5M40 36q6 4 12 0M64 34q4 1 7-2", 2)
        + _to("M45 44h10q0 24 6 32 8 9 24 14H60q-6-3-8-12l-2 12-3-12q-2 9-8 12H15q16-5 24-14 6-8 6-32z") + _to("M8 90h84v3.5H8z")),
    "Tây Ninh": ("Cáp treo núi Bà Đen",
        _to("M4 86Q28 62 44 36q6-8 13 0 18 30 39 50z") + _khoet("M48 46L36 64M56 48l12 20M50 58l-4 14", 2)
        + _net("M8 34L92 10", 2.4) + _net("M27 29v7M68 17v7", 2)
        + _to("M19 36h16q3 0 3 3v8q0 4-4 4H20q-4 0-4-4v-8q0-3 3-3zM60 24h16q3 0 3 3v8q0 4-4 4H61q-4 0-4-4v-8q0-3 3-3z") + _khoet("M20 42h14M61 30h14", 3.4)
        + _to("M6 88h88v4H6z")),
    "Vĩnh Long": ("Dừa xứ Bến Tre",
        '<circle cx="38" cy="46" r="29" fill="MUC"/>' + _khoet("M22 34q4-9 13-11", 2.4)
        + '<g fill="GIAY"><circle cx="34" cy="38" r="2.6"/><circle cx="42" cy="36" r="2.6"/><circle cx="39" cy="44" r="2.6"/></g>'
        + '<circle cx="64" cy="66" r="25" fill="MUC" stroke="GIAY" stroke-width="2.6"/><circle cx="64" cy="66" r="19.5" fill="GIAY"/>'
        + '<circle cx="64" cy="66" r="14" fill="none" stroke="MUC" stroke-width="2"/>' + _net("M55 67q4.500-4 9 0t9 0", 2) + _net("M38 17q8-12 22-9M38 17Q30 6 20 8", 3)),
    "Đồng Tháp": ("Sếu Tràm Chim",
        _to("M58 40q4-16 14-20l12-3-10 6q-7 5-9 18 0 9-7 15-10 8-24 6L12 76q6-16 16-26 14-12 30-10z")
        + _to("M34 46Q22 26 6 22q3 6 8 9-5 0-8-1 4 7 11 9-4 1-7 0 9 14 24 14z") + '<circle cx="73" cy="20.500" r="1.500" fill="GIAY"/>' + _khoet("M22 60q12-12 26-12M26 66q12-8 22-10", 1.7)
        + _net("M40 61l2 27M48 58l-2 30M42 88l6 1M46 88l6 1", 2.4) + _net("M16 92q6-4 12 0t12 0 12 0 12 0 12 0", 2.4) + _net("M82 90Q80 70 86 56M76 90q1-14-3-24", 2)),
    "An Giang": ("Thốt nốt Bảy Núi",
        _to("M46 92q3-26 2-50h5q0 26 4 50z") + "".join(f'<g transform="rotate({a} 50 34)">' + _to("M50 34q-7-14-3-27l3 6 1-9 2 9 4-5q3 14-7 26z") + "</g>" for a in range(-115, 116, 33))
        + '<circle cx="44" cy="43" r="4.500" fill="MUC" stroke="GIAY" stroke-width="1.300"/><circle cx="57" cy="43" r="4.500" fill="MUC" stroke="GIAY" stroke-width="1.300"/><circle cx="50.500" cy="47" r="4.500" fill="MUC" stroke="GIAY" stroke-width="1.300"/>'
        + _to("M6 92q12-20 24-16l8 10 4 6zM94 92Q84 70 72 74L60 92z")),
    "Cà Mau": ("Cua Năm Căn",
        _to("M50 40c20 0 31 9 31 20S68 82 50 82 19 71 19 60s11-20 31-20z") + _khoet("M34 62q16 10 32 0M38 52h.1M62 52h.1", 2.6)
        + _net("M43 40l-2-7M57 40l2-7", 2.4) + '<circle cx="41" cy="31" r="2.800" fill="MUC"/><circle cx="59" cy="31" r="2.800" fill="MUC"/>'
        + _net("M26 48Q14 44 16 32M74 48q12-4 10-16", 4) + _to("M17 34Q4 26 12 10q3 8 7 9 1-6 7-9 6 17-9 24zM83 34q13-8 5-24-3 8-7 9-1-6-7-9-6 17 9 24z")
        + _net("M20 62L8 58 5 66M22 70l-11 2-2 8M28 77l-7 6v7M80 62l12-4 3 8M78 70l11 2 2 8M72 77l7 6v7", 3)),
}
STAMP_INKS = {BAC: "#A8322A", TRUNG: "#1F6F6B", NAM: "#34507A"}
STAMP_RINGS = {
    BAC: '<circle cx="100" cy="100" r="95" fill="none" stroke="MUC" stroke-width="4"/><circle cx="100" cy="100" r="89" fill="none" stroke="MUC" stroke-width="1.500"/>',
    TRUNG: '<circle cx="100" cy="100" r="92" fill="none" stroke="MUC" stroke-width="7" stroke-dasharray="0.100 9.630" stroke-linecap="round"/><circle cx="100" cy="100" r="87" fill="none" stroke="MUC" stroke-width="2"/>',
    NAM: '<circle cx="100" cy="100" r="93" fill="none" stroke="MUC" stroke-width="5" stroke-dasharray="14 5.480"/><circle cx="100" cy="100" r="87.500" fill="none" stroke="MUC" stroke-width="1.500"/>',
}


@st.cache_data(max_entries=400)
def stamp_uri(province, day=""):
    """Con dấu của tỉnh; có ngày là dấu đã đóng, không có ngày là chỗ trống màu nhạt."""
    region = DESTINATIONS[province]["region"]
    ink = STAMP_INKS[region] if day else "#7F9A96"
    title = province.upper()
    size = 19.5 if len(title) < 11 else 17
    below = datetime.strptime(day, "%Y-%m-%d").strftime("%d.%m.%Y") if day else "CHƯA ĐẾN"
    body = (
        STAMP_RINGS[region] + '<circle cx="100" cy="100" r="59" fill="none" stroke="MUC" stroke-width="1.500"/>'
        + '<path id="tren" d="M34.500 100a65.500 65.500 0 01131 0" fill="none"/><path id="duoi" d="M20 100a80 80 0 00160 0" fill="none"/>'
        + f'<g fill="MUC" font-family="\'Be Vietnam Pro\',\'Segoe UI\',Roboto,Arial,sans-serif" font-weight="700" text-anchor="middle">'
        f'<text font-size="{size}" letter-spacing="1.500"><textPath href="#tren" startOffset="50%">{title}</textPath></text>'
        f'<text font-size="15" letter-spacing="2"><textPath href="#duoi" startOffset="50%">{below}</textPath></text>'
        '<circle cx="27" cy="108" r="2.500"/><circle cx="173" cy="108" r="2.500"/></g>'
        + f'<g transform="translate(56 57) scale(.88)">{STAMP_ART[province][1]}</g>')
    svg = f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 200 200">{body}</svg>'
    svg = svg.replace("MUC", ink).replace("GIAY", "#FFFFFF")
    return "data:image/svg+xml;base64," + base64.b64encode(svg.encode("utf-8")).decode("ascii")


# ==================== VIDEO KỶ NIỆM ====================
VIDEO_FPS = 24
VIDEO_FADE = 14          # số khung hình để ảnh này chuyển sang ảnh kia
VIDEO_MAX_PHOTOS = 40
VIDEO_SHAPES = {"Ngang, để xem trên máy tính": (1280, 720), "Dọc, để đăng TikTok hoặc Reels": (720, 1280)}
VIDEO_MUSIC = {"mp3": "mp3", "wav": "wav", "m4a": "mov"}  # đuôi tệp nhạc: cách đọc
# Nhạc có sẵn: các tệp MP3 và danh_sach.json (tên bài, tác giả, cảm giác) nằm chung trong một tệp zip.
# Giấy phép CC BY 4.0 cho dùng và đăng lại tự do, chỉ cần ghi tên tác giả.
MUSIC_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "nhac_nen.zip")
NO_MUSIC, OWN_MUSIC = "Không có nhạc", "Nhạc của tôi (tải tệp lên)"


@st.cache_data(show_spinner=False)
def _read_music(modified):
    """Danh sách nhạc có sẵn: {"tên hiện trong ô chọn": thông tin bài}."""
    try:
        with zipfile.ZipFile(MUSIC_FILE) as pack:
            return {f"{song['mood']}: {song['title']}": song for song in json.loads(pack.read("danh_sach.json"))}
    except (OSError, KeyError, ValueError, zipfile.BadZipFile):
        return {}


def ready_music():
    return _read_music(os.path.getmtime(MUSIC_FILE)) if os.path.exists(MUSIC_FILE) else {}


def _song_bytes(song):
    with zipfile.ZipFile(MUSIC_FILE) as pack:
        return pack.read(song["file"])


def music_credit(song):
    """Lời ghi tên tác giả mà giấy phép yêu cầu."""
    return (f'Nhạc: "{song["title"]}" - {song["artist"]} ({song["site"]}), đã chỉnh âm lượng. '
            f'Giấy phép Creative Commons {song["license"]}: {song["link"]}')


@st.cache_resource
def _video_slot():
    """Web miễn phí yếu, nên mỗi lúc chỉ tạo một video."""
    return threading.Semaphore(1)


def _video_font(size, bold=False):
    return ImageFont.truetype(pdfmetrics.getFont(_pdf_fonts()[int(bold)]).face.filename, size)


def _video_words(text):
    """Bỏ biểu tượng cảm xúc vì font chữ không vẽ được."""
    kept = "".join(c for c in str(text) if ord(c) < 0x2190 or unicodedata.category(c)[0] == "L")
    return " ".join(kept.split())


def _wrap(text, font, width, lines):
    """Chia chữ thành nhiều dòng cho vừa khung; dài quá thì cắt bớt."""
    out, words = [], _video_words(text).split()
    while words and len(out) < lines:
        line = words.pop(0)
        while words and font.getlength(f"{line} {words[0]}") <= width:
            line += f" {words.pop(0)}"
        while font.getlength(line) > width:
            line = line[:-1]
        out.append(line)
    if words:
        last = out[-1]
        while last and font.getlength(last + "...") > width:
            last = last[:-1]
        out[-1] = last.rstrip() + "..."
    return out


def _photo_frame(raw, size):
    """Đặt trọn ảnh vào khung, chỗ thừa phủ bằng chính ảnh đó làm mờ."""
    with Image.open(BytesIO(raw)) as opened:
        photo = opened.convert("RGB")
    small = (size[0] // 8, size[1] // 8)
    back = ImageOps.fit(photo, small).filter(ImageFilter.GaussianBlur(5)).resize(size, Image.Resampling.BICUBIC)
    back = back.point(lambda v: int(v * .55))
    # Ảnh gần đúng tỉ lệ khung thì cho phủ kín, lệch nhiều thì giữ nguyên cả ảnh
    ratio = (photo.width / photo.height) / (size[0] / size[1])
    if .8 < ratio < 1.25:
        return ImageOps.fit(photo, size, Image.Resampling.LANCZOS)
    front = ImageOps.contain(photo, size, Image.Resampling.LANCZOS)
    back.paste(front, ((size[0] - front.width) // 2, (size[1] - front.height) // 2))
    return back


def _caption_layer(size, title, note):
    """Lớp chữ trong suốt ở cạnh dưới ảnh."""
    layer = Image.new("RGBA", size, (0, 0, 0, 0))
    unit, edge = min(size), round(min(size) * .06)
    big, small = _video_font(round(unit * .05), True), _video_font(round(unit * .034))
    rows = [(line, big, (255, 255, 255, 255)) for line in _wrap(title, big, size[0] - 2 * edge, 2)]
    rows += [(line, small, (241, 247, 244, 255)) for line in _wrap(note, small, size[0] - 2 * edge, 3)]
    if not rows:
        return layer
    tall = sum(font.size * 1.4 for _, font, _ in rows)
    top = size[1] - edge - tall
    start = max(0, int(top - edge * 1.6))
    shade = Image.linear_gradient("L").resize((size[0], size[1] - start)).point(lambda v: int(v * .82))
    dark = Image.new("RGBA", shade.size, (10, 38, 42, 255))
    dark.putalpha(shade)
    layer.paste(dark, (0, start))
    pen = ImageDraw.Draw(layer)
    for line, font, color in rows:
        pen.text((edge, top), line, font=font, fill=color)
        top += font.size * 1.4
    return layer


def _title_card(size, title, note, stamps, credit=""):
    """Trang mở đầu và kết thúc: bản đồ Việt Nam với các tỉnh đã đến sáng màu."""
    card = Image.new("RGB", (size[0] * 2, size[1] * 2), "#12383D")  # vẽ gấp đôi rồi thu nhỏ cho mịn
    pen, tall = ImageDraw.Draw(card), size[1] > size[0]
    shapes = _read_map(os.path.getmtime(MAP_FILE)) if os.path.exists(MAP_FILE) else None
    if shapes:
        points = [p for area in shapes["provinces"] for part in area["coordinates"] for p in part[0]]
        points += [i["at"] for i in shapes["islands"]]
        west, east = min(p[0] for p in points), max(p[0] for p in points)
        south, north = min(p[1] for p in points), max(p[1] for p in points)
        height = card.height * (.5 if tall else .84)
        scale = height / (north - south)
        left = (card.width - (east - west) * scale) / 2 if tall else card.width * .97 - (east - west) * scale
        top = card.height * (.42 if tall else .08)
        spot = lambda p: (left + (p[0] - west) * scale, top + (north - p[1]) * scale)
        color = lambda name: "#F2B33D" if name in stamps else "#2C5A5F"
        for area in shapes["provinces"]:
            for part in area["coordinates"]:
                pen.polygon([spot(p) for p in part[0]], fill=color(area["name"]), outline="#12383D", width=2)
        for island in shapes["islands"]:
            x, y = spot(island["at"])
            pen.ellipse((x - 5, y - 5, x + 5, y + 5), fill=color(island["name"]))
    unit = min(size) * 2
    big, small = _video_font(round(unit * .085), True), _video_font(round(unit * .04))
    width = card.width * (.86 if tall else .5)
    rows = [(line, big, "#FFFFFF") for line in _wrap(title, big, width, 3)]
    rows += [(line, small, "#F2B33D") for line in _wrap(note, small, width, 3)]
    y = card.height * .12 if tall else (card.height - sum(f.size * 1.35 for _, f, _ in rows)) / 2
    for line, font, fill in rows:
        x = (card.width - font.getlength(line)) / 2 if tall else card.width * .06
        pen.text((x, y), line, font=font, fill=fill)
        y += font.size * 1.35
    if credit:
        tiny = _video_font(round(unit * .026))
        lines = _wrap(credit, tiny, card.width * (.86 if tall else .5), 4)
        y = card.height * .95 - len(lines) * tiny.size * 1.4
        for line in lines:
            x = (card.width - tiny.getlength(line)) / 2 if tall else card.width * .06
            pen.text((x, y), line, font=tiny, fill="#D3E2DB")
            y += tiny.size * 1.4
    return card.resize(size, Image.Resampling.LANCZOS)


def _video_frames(slides, size, hold):
    """Từng khung hình của video. Mỗi slide là (hàm tạo ảnh, lớp chữ hoặc None); ảnh có chữ thì phóng to dần."""
    count, before = hold + VIDEO_FADE, None
    for number, (draw, words) in enumerate(slides):
        picture, frames = draw(), []
        for step in range(count):
            if words is None:
                frame = picture
            else:
                part = step / (count - 1)
                zoom = 1 + .07 * (part if number % 2 else 1 - part)
                dx, dy = size[0] * (1 - 1 / zoom) / 2, size[1] * (1 - 1 / zoom) / 2
                frame = picture.resize(size, Image.Resampling.BILINEAR, box=(dx, dy, size[0] - dx, size[1] - dy))
                frame.paste(words, (0, 0), words)
            if before and step < VIDEO_FADE:
                frame = Image.blend(before[step], frame, (step + 1) / (VIDEO_FADE + 1))
            if step >= hold and number < len(slides) - 1:
                frames.append(frame)  # giữ lại để hòa vào slide sau
            else:
                yield frame
        before = frames


def make_video(slides, size, seconds, music=None, progress=None):
    """Ghép các slide thành video MP4; music là (nội dung, đuôi tệp). Trả về nội dung video."""
    import imageio_ffmpeg
    hold = round(seconds * VIDEO_FPS)
    total = len(slides) * hold + VIDEO_FADE
    with tempfile.TemporaryDirectory() as folder:
        target, log_path = os.path.join(folder, "video.mp4"), os.path.join(folder, "log.txt")
        command = [imageio_ffmpeg.get_ffmpeg_exe(), "-y", "-loglevel", "error", "-f", "rawvideo", "-pix_fmt", "rgb24",
                   "-s", f"{size[0]}x{size[1]}", "-r", str(VIDEO_FPS), "-i", "pipe:0"]
        if music:
            sound = os.path.join(folder, "nhac")
            with open(sound, "wb") as f:
                f.write(music[0])
            # Chỉ đọc đúng loại nhạc đã cho phép và chỉ đọc tệp trên máy
            command += ["-stream_loop", "-1", "-protocol_whitelist", "file", "-f", VIDEO_MUSIC[music[1]], "-i", sound,
                        "-map", "0:v", "-map", "1:a:0", "-c:a", "aac", "-b:a", "160k",
                        "-af", f"afade=t=out:st={max(0, total / VIDEO_FPS - 2.5):.2f}:d=2.5"]
        command += ["-t", f"{total / VIDEO_FPS:.3f}", "-c:v", "libx264", "-preset", "veryfast", "-crf", "23",
                    "-pix_fmt", "yuv420p", "-threads", "2", "-movflags", "+faststart", target]
        with open(log_path, "wb") as log:
            process = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=log,
                                       creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
            try:
                for number, frame in enumerate(_video_frames(slides, size, hold), start=1):
                    process.stdin.write(frame.tobytes())
                    if progress and number % 12 == 0:
                        progress(min(1.0, number / total))
                process.stdin.close()
                process.wait(timeout=180)
            except (BrokenPipeError, OSError, subprocess.TimeoutExpired):
                pass
            finally:
                if process.poll() is None:
                    process.kill()
                process.wait()
        if process.returncode or not os.path.exists(target):
            with open(log_path, "r", encoding="utf-8", errors="replace") as log:
                print("Lỗi ghép video:", log.read()[-500:])
            raise RuntimeError("Tệp nhạc không đọc được, bạn thử tệp khác nhé." if music
                               else "Chưa ghép được video, bạn thử lại nhé.")
        with open(target, "rb") as f:
            return f.read()


def memory_slides(memories, stamps, size, title, credit=""):
    """Mở đầu, từng ảnh theo ngày, rồi trang kết."""
    days = [m["date"] for m in memories]
    span = " - ".join(dict.fromkeys(f"{date.fromisoformat(d):%d/%m/%Y}" for d in (min(days), max(days))))
    slides = [(lambda: _title_card(size, title, span, {m["province"] for m in memories}), None)]
    left = VIDEO_MAX_PHOTOS
    for memory in memories:
        where = ", ".join(x for x in (memory.get("place"), memory["province"]) if x)
        note = f"{date.fromisoformat(memory['date']):%d/%m/%Y}"
        for number, photo_id in enumerate(memory.get("photos", [])[:left]):
            raw = read_photo(photo_id)
            if raw:
                text = f"{note}. {memory['text']}" if memory.get("text") and not number else note
                slides.append((partial(_photo_frame, raw, size), _caption_layer(size, where, text)))
                left -= 1
    count = len(slides) - 1
    slides.append((lambda: _title_card(size, f"Đã đến {len(stamps)}/{len(DESTINATIONS)} tỉnh, thành",
                                       "Hộ chiếu Việt Nam", set(stamps), credit), None))
    return slides, count


def show_video_maker(memories, stamps):
    section_title("Video kỷ niệm")
    with_photos = [m for m in memories if m.get("photos")]
    if not with_photos:
        st.info("Khi có kỷ niệm kèm ảnh, bạn ghép được ảnh thành video ở đây.")
        return
    if not can_make_video():
        st.info("Máy này chưa có phần tạo video. Bạn mở cửa sổ lệnh, chạy dòng dưới đây một lần, rồi mở lại ứng dụng.")
        st.code("python -m pip install imageio-ffmpeg", language=None)
        return

    groups = {"Tất cả kỷ niệm": with_photos}
    for memory in with_photos:
        if memory.get("trip"):
            groups.setdefault(f"Chuyến đi: {memory['trip']}", []).append(memory)
    for memory in with_photos:
        groups.setdefault(f"Tỉnh, thành: {memory['province']}", []).append(memory)
    with st.container(border=True, key="memory_card_video"):
        c1, c2 = st.columns(2)
        group = c1.selectbox("Lấy ảnh từ", list(groups), key="video_group")
        shape = c2.selectbox("Kiểu video", list(VIDEO_SHAPES), key="video_shape")
        title = c1.text_input("Tên video", value="Những nơi mình đã qua", max_chars=60, key="video_title")
        seconds = c2.slider("Mỗi ảnh hiện mấy giây", 2.0, 6.0, 3.0, .5, key="video_seconds")
        songs = ready_music()
        pick = st.selectbox("Nhạc nền", [NO_MUSIC, *songs, OWN_MUSIC], key="video_song")
        song, music = songs.get(pick), None
        if song:
            st.audio(_song_bytes(song), format="audio/mpeg")
            st.caption(f"Nhạc miễn phí của {song['artist']}. Tên bài và tác giả được ghi sẵn ở cuối video.")
        elif pick == OWN_MUSIC:
            music = st.file_uploader("Chọn tệp nhạc (loại MP3, M4A hoặc WAV)", type=list(VIDEO_MUSIC), key="video_music")
            st.caption("Nhạc có bản quyền có thể bị TikTok, Facebook hoặc YouTube tắt tiếng khi bạn đăng lên.")
        chosen = sorted(groups.get(group, with_photos), key=lambda m: (m["date"], m.get("created", "")))
        photos = sum(len(m["photos"]) for m in chosen)
        if photos > VIDEO_MAX_PHOTOS:
            st.caption(f"Có {photos} ảnh, video sẽ lấy {VIDEO_MAX_PHOTOS} ảnh đầu tiên theo ngày.")
        if pick == OWN_MUSIC and not music:
            st.caption("Bạn chưa chọn tệp nhạc, nên video sẽ không có tiếng.")
        if st.button("🎬 Tạo video", type="primary", key="video_make"):
            st.session_state.pop("video", None)
            st.session_state.pop("video_credit", None)
            slot = _video_slot()
            if not slot.acquire(blocking=False):
                st.warning("Đang có một video khác được tạo. Bạn đợi một chút rồi bấm lại nhé.")
            else:
                try:
                    bar = st.progress(0.0, "Đang ghép ảnh thành video...")
                    slides, count = memory_slides(chosen, stamps, VIDEO_SHAPES[shape], title.strip() or "Kỷ niệm",
                                                  music_credit(song) if song else "")
                    if not count:
                        st.error("Chưa mở được ảnh nào, bạn thử lại sau ít phút nhé.")
                    else:
                        if song:
                            sound = (_song_bytes(song), "mp3")
                        else:
                            sound = (music.getvalue(), music.name.rsplit(".", 1)[-1].lower()) if music else None
                        st.session_state["video"] = make_video(
                            slides, VIDEO_SHAPES[shape], seconds, sound,
                            lambda part: bar.progress(part, f"Đang ghép ảnh thành video... {part * 100:.0f}%"))
                        if song:
                            st.session_state["video_credit"] = music_credit(song)
                    bar.empty()
                except (RuntimeError, OSError) as error:
                    bar.empty()
                    st.error(str(error))
                finally:
                    slot.release()
        if st.session_state.get("video"):
            _, middle, _ = st.columns([1, 2, 1]) if VIDEO_SHAPES[shape][0] < VIDEO_SHAPES[shape][1] else (None, st, None)
            middle.video(st.session_state["video"], format="video/mp4")
            st.download_button("⬇️ Tải video về máy", st.session_state["video"], file_name="video_ky_niem.mp4",
                               mime="video/mp4", type="primary", use_container_width=True, key="video_save")
            if st.session_state.get("video_credit"):
                st.caption("Khi đăng video lên mạng, bạn dán thêm dòng này vào phần mô tả. "
                           "Đây là điều tác giả yêu cầu để được dùng nhạc miễn phí.")
                st.code(st.session_state["video_credit"], language=None, wrap_lines=True)


# ==================== PAGE 5: HỘ CHIẾU ====================
MAP_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ban_do_tinh.json")
MEMORY_PAGE = 6  # số kỷ niệm hiện sẵn

# Danh hiệu theo số tỉnh/thành đã đi
PASSPORT_RANKS = [(34, "Đi khắp Việt Nam"), (25, "Nhà thám hiểm"), (15, "Người mê xê dịch"),
                  (8, "Phượt thủ"), (3, "Bàn chân đã quen đường"), (1, "Bước chân đầu tiên"), (0, "Sẵn sàng lên đường")]


@st.cache_data
def _read_map(modified):
    try:
        with open(MAP_FILE, "r", encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


def _pick_from_map():
    picked = (st.session_state.get("passport_map") or {}).get("selection", {}).get("tinh") or []
    if picked and picked[0].get("name") in DESTINATIONS:
        st.session_state["passport_province"] = picked[0]["name"]


def _pick_province(province):
    st.session_state["passport_province"] = province


def show_passport_map(stamps, chosen):
    """Bản đồ 34 tỉnh, thành; bấm vào tỉnh nào thì chọn tỉnh đó."""
    shapes = _read_map(os.path.getmtime(MAP_FILE) if os.path.exists(MAP_FILE) else 0)
    if not shapes:
        st.info("Chưa có tệp ban_do_tinh.json cạnh sd.py nên chưa hiện được bản đồ. Bạn vẫn đóng dấu được ở bên cạnh.")
        return

    def look(name):
        day = stamps.get(name)
        return {"name": name, "fill": STAMP_INKS[DESTINATIONS[name]["region"]] if day else "#C6D6CF",
                "state": f"Đã đến ngày {datetime.strptime(day, '%Y-%m-%d'):%d/%m/%Y}" if day else "Chưa đến",
                "line": "#F2B33D" if name == chosen else "#FFFFFF", "wide": 3 if name == chosen else .8}

    # Tỉnh đang chọn vẽ sau cùng để viền không bị tỉnh bên cạnh che
    provinces = [{"type": "Feature", "geometry": {"type": "MultiPolygon", "coordinates": p["coordinates"]}, **look(p["name"])}
                 for p in sorted(shapes["provinces"], key=lambda p: p["name"] == chosen)]
    islands = [{"lon": i["at"][0], "lat": i["at"][1], **look(i["name"])} for i in shapes["islands"]]
    labels = []
    for name, title in (("Đà Nẵng", "Quần đảo Hoàng Sa"), ("Khánh Hòa", "Quần đảo Trường Sa")):
        dots = [i["at"] for i in shapes["islands"] if i["name"] == name]
        labels.append({"lon": sum(x for x, _ in dots) / len(dots), "lat": min(y for _, y in dots) - .55, "text": title})

    tips = [alt.Tooltip("name:N", title="Tỉnh/thành"), alt.Tooltip("state:N", title="Trạng thái")]
    pick = alt.selection_point(name="tinh", fields=["name"], on="click", clear=False)
    base = dict(fill=alt.Fill("fill:N", scale=None), tooltip=tips)
    chart = alt.layer(
        alt.Chart(alt.Data(values=provinces)).mark_geoshape(cursor="pointer").encode(
            stroke=alt.Stroke("line:N", scale=None), strokeWidth=alt.StrokeWidth("wide:Q", scale=None), **base).add_params(pick),
        alt.Chart(alt.Data(values=islands)).mark_circle(size=26, opacity=1).encode(
            longitude="lon:Q", latitude="lat:Q", **base),
        alt.Chart(alt.Data(values=labels)).mark_text(fontSize=11, color="#4C676A", font="Be Vietnam Pro").encode(
            longitude="lon:Q", latitude="lat:Q", text="text:N"),
    ).project(type="identity", reflectY=True).properties(height=640, background="transparent").configure_view(stroke=None)
    st.altair_chart(chart, use_container_width=True, theme=None, key="passport_map",
                    on_select=_pick_from_map, selection_mode="tinh")


def trip_provinces(trip):
    """Những tỉnh/thành mà chuyến đi ghé qua, đoán từ điểm đến và các hoạt động."""
    text = " " + re.sub(r"[^\w]+", " ", _norm(trip.get("destination", ""))) + " "
    text = re.sub(r" (tp ?)?hcm ", " ho chi minh ", text)
    found = [name for name, info in DESTINATIONS.items()
             if any(f" {re.sub(r'[^a-z0-9]+', ' ', _norm(word)).strip()} " in text for word in [name] + info.get("aka", []))]
    for day, activities in (trip.get("schedule") or {}).items():
        if trip["start_date"] <= day <= trip["end_date"]:
            for activity in activities or []:
                if activity.get("location") in DESTINATIONS and activity["location"] not in found:
                    found.append(activity["location"])
    return found


def trips_to_stamp(data, stamps):
    """Các tỉnh trong những chuyến đã đi mà chưa đóng dấu: [(tỉnh, ngày, tên chuyến)]."""
    waiting = {}
    for trip in sorted(data.get("trips", []), key=lambda t: t["start_date"]):
        if trip["start_date"] <= str(date.today()):
            for province in trip_provinces(trip):
                if province not in stamps:
                    waiting.setdefault(province, (province, trip["start_date"], trip["name"]))
    return list(waiting.values())


def _stamp(province, day):
    passport = load_passport()
    passport["stamps"][province] = day
    save_passport(passport)
    st.session_state["passport_province"] = province
    st.session_state["passport_new"] = province


def _unstamp(province):
    passport = load_passport()
    passport["stamps"].pop(province, None)
    save_passport(passport)


def _delete_memory(memory_id):
    passport = load_passport()
    gone = [m for m in passport["memories"] if m["id"] == memory_id]
    passport["memories"] = [m for m in passport["memories"] if m["id"] != memory_id]
    save_passport(passport)
    for memory in gone:
        delete_photos(memory.get("photos", []))
        if memory.get("video"):
            delete_photos([memory["video"]["id"]])


def _delete_clip(memory_id):
    passport, gone = load_passport(), []
    for memory in passport["memories"]:
        if memory["id"] == memory_id and memory.get("video"):
            gone.append(memory.pop("video")["id"])
    save_passport(passport)
    delete_photos(gone)


def clip_picker(passport, key=None):
    """Ô chọn video và giây bắt đầu; trả về (tệp hoặc None, giây bắt đầu)."""
    if not can_make_video():
        st.caption("Muốn lưu video trên máy này, bạn mở cửa sổ lệnh, chạy một lần dòng "
                   "`python -m pip install imageio-ffmpeg`, rồi mở lại ứng dụng.")
        return None, 0
    if not clip_room(passport):
        st.caption(f"Bạn đã lưu đủ {MAX_ACCOUNT_CLIPS} video. Muốn thêm video mới thì xóa bớt video cũ nhé.")
        return None, 0
    c1, c2 = st.columns([3, 1])
    file = c1.file_uploader(f"Video (1 video, giữ tối đa {CLIP_SECONDS} giây)", type=list(CLIP_TYPES),
                            key=f"{key}_file" if key else None,
                            help="Video được nén nhỏ lại để đỡ tốn chỗ, nên bạn vẫn nên giữ bản gốc.")
    start = c2.number_input("Lấy từ giây thứ", min_value=0, max_value=3600, value=0, step=1,
                            key=f"{key}_start" if key else None,
                            help=f"Video dài hơn {CLIP_SECONDS} giây thì chỉ giữ {CLIP_SECONDS} giây tính từ đây.")
    return file, int(start)


def save_clip(file, start):
    """Nén rồi lưu video; trả về ({"id", "seconds"}, lỗi)."""
    slot = _video_slot()
    if not slot.acquire(timeout=20):
        return None, "Đang có một video khác được xử lý. Bạn đợi một chút rồi bấm lại nhé."
    try:
        with st.spinner("Đang nén video, có thể mất một hai phút..."):
            made = shrink_clip(file, file.name, start)
    finally:
        slot.release()
    if not made:
        return None, ("Chưa đọc được video này. Bạn thử video khác, hoặc giảm số ở ô \"Lấy từ giây thứ\" "
                      "nếu video ngắn hơn số đó.")
    try:
        return {"id": add_photo(made[0], tail="mp4"), "seconds": made[1]}, None
    except (StorageError, OSError) as error:
        return None, f"Chưa lưu được video. {error}"


def show_province_panel(passport, province):
    stamps, info = passport["stamps"], DESTINATIONS[province]
    day = stamps.get(province, "")
    count = sum(m["province"] == province for m in passport["memories"])
    fresh = " moi" if st.session_state.pop("passport_new", None) == province else ""
    show_html(f"""
    <div class="stamp-page"><img class="{'dong' if day else 'trong'}{fresh}" src="{stamp_uri(province, day)}" alt="Con dấu {province}">
        <div class="n">{province}</div>
        <div class="d">{STAMP_ART[province][0]}. {info['region']}.</div></div>
    """)
    if day:
        st.caption(f"Đã đến ngày {datetime.strptime(day, '%Y-%m-%d'):%d/%m/%Y}" + (f", có {count} kỷ niệm." if count else "."))
        c1, c2 = st.columns(2)
        c1.button("🔍 Khám phá", key="passport_explore", use_container_width=True, on_click=explore_place, args=(province,))
        c2.button("Bỏ con dấu", key="passport_unstamp", use_container_width=True, disabled=bool(count),
                  help="Hãy xóa các kỷ niệm ở tỉnh này trước." if count else None, on_click=_unstamp, args=(province,))
    else:
        when = st.date_input("Bạn đến đây ngày nào?", value=date.today(), max_value=date.today(),
                             min_value=date(1950, 1, 1), format="DD/MM/YYYY", key=f"passport_day_{province}")
        st.button(f"Đóng dấu {province}", key="passport_stamp", type="primary", use_container_width=True,
                  on_click=_stamp, args=(province, str(when)))


def memory_form(data, passport, province):
    room = photo_room(passport)
    with st.expander(f"✍️ Viết kỷ niệm ở {province}", expanded=False):
        with st.form(f"memory_{province}", clear_on_submit=True):
            c1, c2, c3 = st.columns(3)
            place = c1.text_input("Nơi bạn đã ghé", placeholder="Ví dụ: Hội An", max_chars=100)
            stamped = passport["stamps"].get(province)
            day = c2.date_input("Ngày", value=date.fromisoformat(stamped) if stamped else date.today(),
                                min_value=date(1950, 1, 1), max_value=date.today(), format="DD/MM/YYYY")
            trips = [""] + [t["name"] for t in data.get("trips", []) if t["start_date"] <= str(date.today())]
            trip = c3.selectbox("Thuộc chuyến đi", list(dict.fromkeys(trips)), format_func=lambda n: n or "Không gắn chuyến nào")
            text = st.text_area("Vài dòng kỷ niệm", placeholder="Hôm đó trời thế nào, đi với ai, ăn món gì ngon?", max_chars=2000)
            files = st.file_uploader(f"Ảnh (tối đa {MAX_PHOTOS} ảnh, loại JPG, PNG hoặc WEBP)",
                                     type=["jpg", "jpeg", "png", "webp"], accept_multiple_files=True)
            clip, start = clip_picker(passport)
            if st.form_submit_button("💾 Lưu kỷ niệm", type="primary"):
                files = files or []
                if not text.strip() and not files and not clip:
                    st.error("Bạn viết vài dòng, hoặc chọn ảnh hay video nhé.")
                    return
                if len(files) > MAX_PHOTOS:
                    st.error(f"Mỗi kỷ niệm có tối đa {MAX_PHOTOS} ảnh. Bạn chọn lại nhé.")
                    return
                if len(files) > room:
                    st.error(f"Mỗi tài khoản lưu tối đa {MAX_ACCOUNT_PHOTOS} ảnh, bạn còn thêm được {room} ảnh.")
                    return
                photos = [shrink_photo(f.getvalue()) for f in files]
                if None in photos:
                    st.error("Có tệp không mở được: " + ", ".join(f.name for f, p in zip(files, photos) if p is None))
                    return
                video, problem = save_clip(clip, start) if clip else (None, None)
                if problem:
                    st.error(problem)
                    return
                try:
                    ids = [add_photo(photo) for photo in photos]
                except (StorageError, OSError) as error:
                    st.error(f"Chưa lưu được ảnh. {error}")
                    return
                passport["memories"].append({
                    "id": str(uuid.uuid4()), "province": province, "place": place.strip(), "date": str(day),
                    "text": text.strip(), "trip": trip, "photos": ids, "video": video,
                    "created": datetime.now().isoformat()})
                if province not in passport["stamps"]:
                    passport["stamps"][province] = str(day)
                    st.session_state["passport_new"] = province
                save_passport(passport)
                st.rerun()


def show_memory(memory):
    with st.container(border=True, key=f"memory_card_{memory['id']}"):
        lines = "<br>".join(html.escape(memory.get("text", "")).splitlines())
        where = memory["province"] + (f", {memory['place']}" if memory.get("place") else "")
        trip = f" · {html.escape(memory['trip'])}" if memory.get("trip") else ""
        show_html(f"""
        <div class="memory"><img src="{stamp_uri(memory['province'], memory['date'])}" alt="">
            <div><div class="n">{html.escape(where)}</div>
            <div class="d">{datetime.strptime(memory['date'], '%Y-%m-%d'):%d/%m/%Y}{trip}</div>
            <div class="t">{lines}</div></div></div>
        """)
        photos = [p for p in map(read_photo, memory.get("photos", [])) if p]
        for start in range(0, len(photos), 3):
            for col, photo in zip(st.columns(3), photos[start:start + 3]):
                col.image(photo, use_container_width=True)
        if len(photos) < len(memory.get("photos", [])):
            st.caption("Có ảnh chưa mở được.")
        clip = memory.get("video")
        # Bấm mới tải video, để trang mở nhanh và đỡ tốn dung lượng truyền miễn phí
        if clip and st.toggle(f"▶️ Xem video ({clip.get('seconds', 0)} giây)", key=f"m_play_{memory['id']}"):
            body = read_photo(clip["id"], "mp4")
            if body:
                st.columns([3, 2])[0].video(body, format="video/mp4")
            else:
                st.caption("Video chưa mở được, bạn thử lại sau ít phút nhé.")
        c1, c2, _ = st.columns([1, 1, 3])
        with c1.popover("✏️ Sửa", use_container_width=True):
            place = st.text_input("Nơi bạn đã ghé", memory.get("place", ""), max_chars=100, key=f"m_place_{memory['id']}")
            text = st.text_area("Kỷ niệm", memory.get("text", ""), max_chars=2000, key=f"m_text_{memory['id']}")
            file, start = (None, 0) if clip else clip_picker(load_passport(), f"m_clip_{memory['id']}")
            if st.button("💾 Lưu", key=f"m_save_{memory['id']}", type="primary"):
                video, problem = save_clip(file, start) if file else (clip, None)
                if problem:
                    st.error(problem)
                else:
                    memory.update(place=place.strip(), text=text.strip(), video=video)
                    save_passport(load_passport_with(memory))
                    st.rerun()
            if clip:
                st.button("Xóa video, giữ lại kỷ niệm", key=f"m_noclip_{memory['id']}", on_click=_delete_clip,
                          args=(memory["id"],))
        with c2.popover("🗑️ Xóa", use_container_width=True):
            st.write("Xóa kỷ niệm này cùng ảnh và video? Xóa rồi không lấy lại được.")
            st.button("Xóa hẳn", key=f"m_del_{memory['id']}", type="primary", on_click=_delete_memory, args=(memory["id"],))


def load_passport_with(memory):
    """Hộ chiếu mới nhất, thay kỷ niệm cũ bằng bản vừa sửa."""
    passport = load_passport()
    passport["memories"] = [memory if m["id"] == memory["id"] else m for m in passport["memories"]]
    return passport


def page_passport(data):
    passport = load_passport()
    stamps = {p: d for p, d in passport["stamps"].items() if p in DESTINATIONS}
    memories = passport["memories"]
    hero("lang", "Hộ chiếu Việt Nam", "Đi tới đâu, đóng dấu tới đó. Mỗi tỉnh, thành có một con dấu của riêng mình.", page="passport")
    guest_notice("con dấu, ảnh, video và kỷ niệm")

    done = len(stamps)
    stats_strip([
        ("Tỉnh, thành đã đến", f"{done}/{len(DESTINATIONS)}"),
        ("Đã đi được", f"{done / len(DESTINATIONS) * 100:.0f}% Việt Nam"),
        ("Danh hiệu", next(title for least, title in PASSPORT_RANKS if done >= least)),
        ("Kỷ niệm", len(memories)),
    ])

    waiting = trips_to_stamp(data, stamps)
    if waiting:
        section_title("Chuyến đã đi, chưa đóng dấu")
        for row in range(0, min(len(waiting), 6), 3):
            for col, (province, day, trip) in zip(st.columns(3), waiting[row:row + 3]):
                col.button(f"Đóng dấu {province}", key=f"wait_{province}", use_container_width=True,
                           on_click=_stamp, args=(province, day), help=f"Từ chuyến: {trip}")

    if st.session_state.get("passport_province") not in DESTINATIONS:
        st.session_state["passport_province"] = next(iter(stamps), "Hà Nội")
    left, right = st.columns([1.35, 1], gap="large")
    with right:
        province = st.selectbox("Chọn tỉnh, thành (hoặc bấm trên bản đồ)", list(DESTINATIONS), key="passport_province")
        show_province_panel(passport, province)
    with left:
        show_passport_map(stamps, province)
        show_html('<div class="legend">' + "".join(
            f'<span><i style="background:{color}"></i>{region}</span>' for region, color in STAMP_INKS.items())
            + '<span><i style="background:#C6D6CF"></i>Chưa đến</span></div>')
    memory_form(data, passport, province)

    section_title("Sổ con dấu")
    for region, ink in STAMP_INKS.items():
        names = [p for p, info in DESTINATIONS.items() if info["region"] == region]
        show_html(f'<div class="stamp-region" style="color:{ink}">{region}: {sum(p in stamps for p in names)}/{len(names)}</div>'
                  '<div class="stamps">' + "".join(
                      f'<img class="{"dong" if p in stamps else "trong"}" style="--xoay:{sum(map(ord, p)) % 17 - 8}deg" '
                      f'src="{stamp_uri(p, stamps.get(p, ""))}" alt="{p}{", đã đến" if p in stamps else ", chưa đến"}" title="{p}: {STAMP_ART[p][0]}">'
                      for p in names) + "</div>")

    section_title("Kỷ niệm")
    if not memories:
        st.info("Chưa có kỷ niệm nào. Bạn chọn một tỉnh rồi bấm \"Viết kỷ niệm\" ở trên nhé.")
    ordered = sorted(memories, key=lambda m: (m["date"], m.get("created", "")), reverse=True)
    limit = st.session_state.get("memory_limit", MEMORY_PAGE)
    for memory in ordered[:limit]:
        show_memory(memory)
    if len(ordered) > limit:
        st.button(f"Xem thêm {len(ordered) - limit} kỷ niệm", key="memory_more",
                  on_click=lambda: st.session_state.update(memory_limit=limit + MEMORY_PAGE))
    show_video_maker(memories, stamps)
    st.caption("Ranh giới tỉnh, thành trên bản đồ đã được vẽ đơn giản. Dữ liệu: Overture Maps Foundation, © những người đóng góp OpenStreetMap.")


# ==================== PAGE 6: TÀI KHOẢN ====================
def go_to_account():
    st.session_state["nav_page"] = PAGE_ACCOUNT


def guest_notice(what="chuyến đi"):
    """Nhắc đăng nhập khi dữ liệu chưa được lưu vào tài khoản nào."""
    if DATABASE_URL and not current_user():
        c1, c2 = st.columns([4, 1.3], vertical_alignment="center")
        c1.warning(f"Bạn chưa đăng nhập, nên {what} sẽ mất khi bạn đóng trang này. "
                   "Đăng nhập xong, những gì bạn vừa làm sẽ được lưu vào tài khoản.")
        c2.button("👤 Đăng nhập", key="guest_login", use_container_width=True, type="primary", on_click=go_to_account)


def _login_forms():
    tab_in, tab_new, tab_lost = st.tabs(["Đăng nhập", "Đăng ký", "Quên mật khẩu"])
    with tab_in, st.form("login"):
        name = st.text_input("Tên đăng nhập", max_chars=30)
        password = st.text_input("Mật khẩu", type="password")
        remember = st.checkbox(f"Nhớ tôi trên máy này trong {LOGIN_DAYS} ngày", value=True,
                               help="Bỏ chọn nếu bạn đang dùng máy của người khác.")
        if st.form_submit_button("Đăng nhập", type="primary"):
            user, problem = _verify(name, password, "password")
            if problem:
                st.error(problem)
            else:
                start_login(user, remember)
                st.rerun()
    with tab_new, st.form("register"):
        name = st.text_input("Chọn tên đăng nhập", max_chars=30, help="3 đến 30 ký tự, không có dấu cách.")
        password = st.text_input("Mật khẩu (ít nhất 8 ký tự)", type="password")
        again = st.text_input("Nhập lại mật khẩu", type="password")
        st.caption("Nên dùng mật khẩu riêng, đừng dùng lại mật khẩu email hay ngân hàng.")
        if st.form_submit_button("Tạo tài khoản", type="primary"):
            problem = account_problem(name, password, again)
            user = None
            if not problem:
                user, recovery = register(name, password)
                problem = None if user else "Tên này đã có người dùng, bạn chọn tên khác nhé."
            if problem:
                st.error(problem)
            else:
                st.session_state["new_recovery"] = recovery
                start_login(user, True)
                st.rerun()
    with tab_lost, st.form("recover"):
        st.caption("Dùng mã khôi phục bạn đã cất khi đăng ký.")
        name = st.text_input("Tên đăng nhập", max_chars=30, key="lost_name")
        code = st.text_input("Mã khôi phục", max_chars=40)
        password = st.text_input("Mật khẩu mới (ít nhất 8 ký tự)", type="password")
        again = st.text_input("Nhập lại mật khẩu mới", type="password")
        if st.form_submit_button("Đặt mật khẩu mới", type="primary"):
            problem = password_problem(password, again)
            if not problem:
                user, problem = _verify(name, _tidy_recovery(code), "recovery")
            if problem:
                st.error(problem)
            else:
                st.session_state["new_recovery"] = set_password(user["id"], password, new_recovery=True)
                start_login(user, True)
                st.rerun()


def _backup_box():
    section_title("Sao lưu")
    st.write("Tải chuyến đi, con dấu, kỷ niệm, ảnh và video về máy trong một tệp. Tệp này cũng dùng để chuyển dữ liệu "
             "từ máy của bạn lên web, hoặc ngược lại.")
    c1, c2 = st.columns(2, gap="large")
    with c1:
        if st.button("Chuẩn bị tệp sao lưu", use_container_width=True):
            st.session_state["backup"] = make_backup()
        if st.session_state.get("backup"):
            st.download_button("⬇️ Tải tệp sao lưu", st.session_state["backup"],
                               file_name=f"travel_planner_{date.today():%Y-%m-%d}.zip", mime="application/zip",
                               use_container_width=True, type="primary")
    with c2, st.form("restore", clear_on_submit=True):
        file = st.file_uploader("Chọn tệp sao lưu (.zip)", type=["zip"])
        if st.form_submit_button("Đưa dữ liệu vào đây") and file:
            try:
                trips, stamps, memories = restore_backup(file)
                st.success(f"Đã thêm {trips} chuyến đi, {stamps} con dấu và {memories} kỷ niệm. Những gì có sẵn vẫn giữ nguyên.")
            except (ValueError, StorageError) as error:
                st.error(str(error))


def page_account():
    user = current_user()
    hero("cau", "Tài khoản", f"Xin chào {html.escape(user['name'])}. Dữ liệu của bạn được lưu trong tài khoản này."
         if user else "Đăng ký một lần, lần sau vào lại vẫn còn chuyến đi và kỷ niệm của mình.", page="account")
    if st.session_state.get("new_recovery"):
        st.success("Xong rồi! Đây là mã khôi phục của bạn, chỉ hiện một lần này. "
                   "Hãy chụp lại hoặc chép ra giấy, vì quên mật khẩu mà không có mã thì không lấy lại được tài khoản.")
        st.code(st.session_state["new_recovery"], language=None)
        st.button("Tôi đã cất mã", on_click=lambda: st.session_state.pop("new_recovery", None))
    if not DATABASE_URL:
        st.info("Phần đăng ký chưa được bật ở đây, nên mọi thứ đang lưu trong tệp cạnh ứng dụng. "
                "Nếu đây là máy của bạn thì bạn cứ dùng bình thường. Nếu đây là trang web nhiều người vào "
                "thì ai mở link cũng thấy chung dữ liệu, bạn đừng lưu ảnh riêng tư.")
    elif not user:
        try:
            _login_forms()
        except StorageError as error:
            st.error(str(error))
        return
    else:
        st.button("Đăng xuất", key="logout", on_click=end_login)
        with st.expander("🔑 Đổi mật khẩu"), st.form("change_password", clear_on_submit=True):
            old = st.text_input("Mật khẩu đang dùng", type="password")
            new = st.text_input("Mật khẩu mới (ít nhất 8 ký tự)", type="password")
            again = st.text_input("Nhập lại mật khẩu mới", type="password")
            if st.form_submit_button("Đổi mật khẩu", type="primary"):
                try:
                    problem = password_problem(new, again) or _verify(user["name"], old, "password")[1]
                    if not problem:
                        set_password(user["id"], new)
                except StorageError as error:
                    problem = str(error)
                if problem:
                    st.error(problem)
                else:
                    st.success("Đã đổi mật khẩu. Lần sau mở trang, máy nào cũng cần đăng nhập lại.")
        with st.expander("🗑️ Xóa tài khoản"), st.form("delete_account"):
            st.write("Xóa tài khoản sẽ xóa hết chuyến đi, con dấu, kỷ niệm, ảnh và video. Xóa rồi không lấy lại được.")
            password = st.text_input("Mật khẩu", type="password", key="delete_password")
            sure = st.checkbox("Tôi muốn xóa hết")
            if st.form_submit_button("Xóa tài khoản"):
                try:
                    problem = (None if sure else "Bạn đánh dấu vào ô xác nhận trước nhé.") or _verify(user["name"], password, "password")[1]
                    if not problem:
                        with _db() as conn:
                            conn.execute("DELETE FROM tp_users WHERE id = %s", (user["id"],))
                except StorageError as error:
                    problem = str(error)
                if problem:
                    st.error(problem)
                else:
                    end_login(leave=False)
                    st.rerun()
    _backup_box()


# ==================== MAIN APP ====================

resume_login()
try:
    data = load_data()
    load_passport()
except StorageError as error:
    st.error(str(error))
    st.button("Thử lại")
    st.stop()

# Giao diện điều hướng
st.markdown(APP_CSS + scene_css() + icon_css(), unsafe_allow_html=True)
st.sidebar.markdown(
    '<div class="brand">Travel <span>Planner</span></div>'
    '<div class="brand-sub">Sổ tay du lịch Việt Nam</div>',
    unsafe_allow_html=True)

page = st.sidebar.radio(
    "MENU",
    [
        "🏠 Trang chủ",
        "🔍 Khám phá địa điểm",
        "🎒 Đồ mang đi",
        "📋 Chuyến đi của tôi",
        "📅 Lập lịch trình",
        "🛂 Hộ chiếu Việt Nam",
        PAGE_ACCOUNT
    ],
    key="nav_page"
)
if DATABASE_URL:
    st.sidebar.caption(f"Đang đăng nhập: {html.escape(current_user()['name'])}" if current_user() else "Bạn chưa đăng nhập.")
if st.session_state.get("save_error"):
    st.error(f"Thay đổi gần nhất CHƯA được lưu. {st.session_state['save_error']}")
if st.session_state.get("save_notice"):
    st.warning(st.session_state.pop("save_notice"))

if page == "🏠 Trang chủ":
    page_home(data)

elif page == "🔍 Khám phá địa điểm":
    page_explore(data)

elif page == "📋 Chuyến đi của tôi":
    page_trips(data)

elif page == "📅 Lập lịch trình":
    page_schedule(data)

elif page == "🎒 Đồ mang đi":
    page_packing(data)

elif page == "🛂 Hộ chiếu Việt Nam":
    page_passport(data)

elif page == PAGE_ACCOUNT:
    page_account()

cookie_frame()
name_the_app()

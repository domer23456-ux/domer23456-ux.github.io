"""
GlobaLauncher 2.0 — красивый лаунчер Minecraft.

Установка:
    pip install customtkinter minecraft-launcher-lib pillow

Запуск:
    python GlobaLauncher.py

Вход через Microsoft: вставьте свой Azure CLIENT_ID ниже
(redirect URI: https://login.live.com/oauth20_desktop.srf).
Без него работает офлайн-режим.
"""

import array
import base64
import ctypes
import hashlib
import io
import json
import math
import os
import queue
import random
import re
import shutil
import subprocess
import sys
import threading
import tempfile
import time
import traceback
import urllib.error
import urllib.request
import uuid
import wave
import zipfile
import webbrowser
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tkinter import Canvas, filedialog, messagebox, simpledialog
from tkinter import font as tkfont
from urllib.parse import quote, urlencode

import customtkinter as ctk
import minecraft_launcher_lib as mll
from PIL import Image, ImageDraw, ImageFont

try:
    import winsound
except ImportError:  # не Windows
    winsound = None

# ───────────────────────── константы ─────────────────────────
APP_NAME = "GlobaLauncher"
APP_VERSION = "2.3"
CLIENT_ID = ""  # <- Azure Client ID для входа через Microsoft
REDIRECT_URL = "https://login.live.com/oauth20_desktop.srf"

CONFIG_DIR = Path(mll.utils.get_minecraft_directory()).parent / ".globalauncher"
CONFIG_FILE = CONFIG_DIR / "config.json"

BG = "#0b0d12"
PANEL = "#11141b"
CARD = "#161a23"
CARD2 = "#1d222d"
BORDER = "#262c3a"
TEXT = "#e8ecf3"
MUTED = "#8a93a6"
ERR = "#f87171"
WARN = "#fbbf24"

# имя: (акцент, hover, градиент слева, градиент справа)
THEMES = {
    "Изумруд": ("#22c55e", "#16a34a", (8, 36, 28), (34, 160, 90)),
    "Океан": ("#38bdf8", "#0ea5e9", (8, 24, 52), (30, 130, 200)),
    "Аметист": ("#a78bfa", "#8b5cf6", (24, 14, 52), (120, 90, 220)),
    "Закат": ("#fb923c", "#f97316", (48, 16, 14), (220, 100, 40)),
    "Роза": ("#f472b6", "#ec4899", (46, 12, 34), (200, 70, 140)),
}

DEFAULT_CONFIG = {
    "username": "Player", "version": "", "loader": "Vanilla", "ram": 4096,
    "java_path": "", "jvm_args": "", "show_snapshots": False,
    "close_on_launch": False, "fullscreen": False, "theme": "Изумруд",
    "ms_refresh_token": "", "game_dir": "", "ask_dir_each_time": False,
    "sound": True, "sound_volume": 60, "intro": True, "snow": True,
    "ask_mod_version": True,
    "builds": [], "selected_build": "", "reveal": True,
}


def load_config():
    data = dict(DEFAULT_CONFIG)
    try:
        data.update(json.loads(CONFIG_FILE.read_text(encoding="utf-8")))
    except Exception:
        pass
    return data


CONFIG_DIR.mkdir(parents=True, exist_ok=True)
CFG = load_config()
ACCENT = ACCENT_HOVER = ""
GRAD_A = GRAD_B = (0, 0, 0)


def set_theme(name):
    global ACCENT, ACCENT_HOVER, GRAD_A, GRAD_B
    if name not in THEMES:
        name = "Изумруд"
    ACCENT, ACCENT_HOVER, GRAD_A, GRAD_B = THEMES[name]


set_theme(CFG["theme"])
ctk.set_appearance_mode("dark")
ctk.set_default_color_theme("green")


# ───────────────────────── утилиты ─────────────────────────
def to_hex(c):
    return "#%02x%02x%02x" % tuple(max(0, min(255, int(v))) for v in c)


def from_hex(h):
    h = h.lstrip("#")
    return tuple(int(h[i:i + 2], 16) for i in (0, 2, 4))


def mix(a, b, t):
    return tuple(a[i] + (b[i] - a[i]) * t for i in range(3))


def total_ram_mb():
    """Объём оперативной памяти компьютера в МБ."""
    try:
        if sys.platform == "win32":
            class MemStat(ctypes.Structure):
                _fields_ = [("dwLength", ctypes.c_ulong), ("dwMemoryLoad", ctypes.c_ulong),
                            ("ullTotalPhys", ctypes.c_ulonglong), ("ullAvailPhys", ctypes.c_ulonglong),
                            ("ullTotalPageFile", ctypes.c_ulonglong), ("ullAvailPageFile", ctypes.c_ulonglong),
                            ("ullTotalVirtual", ctypes.c_ulonglong), ("ullAvailVirtual", ctypes.c_ulonglong),
                            ("ullAvailExtendedVirtual", ctypes.c_ulonglong)]
            st = MemStat()
            st.dwLength = ctypes.sizeof(st)
            ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(st))
            return int(st.ullTotalPhys // (1024 * 1024))
        if sys.platform == "darwin":
            out = subprocess.check_output(["sysctl", "-n", "hw.memsize"]).decode().strip()
            return int(out) // (1024 * 1024)
        return os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") // (1024 * 1024)
    except Exception:
        return 8192


def rounded_avatar(img, px, resample=Image.NEAREST):
    img = img.convert("RGBA").resize((px, px), resample)
    mask = Image.new("L", (px, px), 0)
    ImageDraw.Draw(mask).rounded_rectangle((0, 0, px - 1, px - 1), radius=px // 4, fill=255)
    out = Image.new("RGBA", (px, px), (0, 0, 0, 0))
    out.paste(img, (0, 0), mask)
    return out


def clamp(x, lo=0.0, hi=1.0):
    return max(lo, min(hi, x))


def ease_out(x):
    return 1 - (1 - x) ** 3


def ease_in_out(x):
    return 3 * x * x - 2 * x * x * x


def ease_bounce(x):
    n1, d1 = 7.5625, 2.75
    if x < 1 / d1:
        return n1 * x * x
    if x < 2 / d1:
        x -= 1.5 / d1
        return n1 * x * x + 0.75
    if x < 2.5 / d1:
        x -= 2.25 / d1
        return n1 * x * x + 0.9375
    x -= 2.625 / d1
    return n1 * x * x + 0.984375


def greeting():
    h = time.localtime().tm_hour
    if h < 5:
        return "Доброй ночи"
    if h < 12:
        return "Доброе утро"
    if h < 18:
        return "Добрый день"
    return "Добрый вечер"


def tr_status(t):
    low = t.lower()
    if "librar" in low:
        return "Загрузка библиотек…"
    if "asset" in low:
        return "Загрузка ресурсов…"
    if "java" in low or "runtime" in low:
        return "Установка Java…"
    if "fabric" in low:
        return "Установка Fabric…"
    return t


def path_warnings(path_str):
    """Предупреждения о папках, с которыми игра работает плохо."""
    text = str(path_str)
    out = []
    if "onedrive" in text.lower():
        out.append("Папка внутри OneDrive: синхронизация тысяч мелких файлов игры сильно замедляет "
                   "загрузку и может вызывать зависания. Выберите папку вне OneDrive, например "
                   "C:\\Games\\GlobaLauncher.")
    if not text.isascii():
        out.append("В пути есть не-латинские символы: часть версий и модов может не запускаться. "
                   "Лучше выбрать путь только латиницей.")
    return out


_ICON_PATH = None


def icon_image():
    """Логотип GlobaLauncher (вшит в код, отдельные файлы не нужны)."""
    return Image.open(io.BytesIO(base64.b64decode(ICON_B64))).convert("RGBA")


def icon_path():
    """Создаёт .ico из вшитого логотипа и возвращает путь к нему."""
    global _ICON_PATH
    if _ICON_PATH is None:
        try:
            path = Path(tempfile.gettempdir()) / "globalauncher_icon_v1.ico"
            if not path.exists():
                icon_image().save(path, format="ICO", sizes=[(16, 16), (24, 24), (32, 32), (48, 48),
                                                              (64, 64), (128, 128), (256, 256)])
            _ICON_PATH = str(path)
        except Exception:
            _ICON_PATH = ""
    return _ICON_PATH


def apply_icon(win):
    """Ставит иконку на окно (и повторно через 300 мс — customtkinter сам ставит свою)."""
    try:
        if sys.platform == "win32":
            path = icon_path()
            if not path:
                return

            def go():
                try:
                    win.iconbitmap(path)
                except Exception:
                    pass
            go()
            win.after(300, go)
        else:
            from PIL import ImageTk
            photo = ImageTk.PhotoImage(icon_image().resize((64, 64), Image.LANCZOS))
            win.iconphoto(True, photo)
            win._icon_ref = photo
    except Exception:
        pass


def default_game_dir():
    return Path.home() / "GlobaLauncher"


def nearest_existing(path_str):
    """Ближайшая существующая родительская папка (для диалога и подсчёта места)."""
    try:
        p = Path(path_str or ".")
        while not p.exists() and p != p.parent:
            p = p.parent
        return p if p.exists() else Path.home()
    except Exception:
        return Path.home()


def fallback_avatar(name):
    im = Image.new("RGBA", (128, 128), from_hex(ACCENT) + (255,))
    d = ImageDraw.Draw(im)
    letter = (name[:1] or "?").upper()
    try:
        font = ImageFont.truetype("segoeuib.ttf", 72)
        d.text((64, 64), letter, fill=(6, 36, 15), font=font, anchor="mm")
    except Exception:
        d.text((56, 52), letter, fill=(6, 36, 15))
    return im


def draw_cube(cv, cx, cy, s, tag, color=None):
    """Изометрический блок. Без цвета (или зелёный) — блок травы, иначе однотонный блок сборки."""
    k = 0.866 * s
    d = s * 0.28
    if color and color.lower() != "#22c55e":
        base = from_hex(color)
        top = to_hex(mix(base, (255, 255, 255), 0.14))
        left = to_hex(mix(base, (0, 0, 0), 0.32))
        right = to_hex(mix(base, (0, 0, 0), 0.52))
        edge = to_hex(mix(base, (0, 0, 0), 0.72))
        cv.create_polygon(cx - k, cy - s / 2, cx, cy, cx, cy + s, cx - k, cy + s / 2,
                          fill=left, outline=edge, tags=tag)
        cv.create_polygon(cx + k, cy - s / 2, cx, cy, cx, cy + s, cx + k, cy + s / 2,
                          fill=right, outline=edge, tags=tag)
        cv.create_polygon(cx, cy - s, cx + k, cy - s / 2, cx, cy, cx - k, cy - s / 2,
                          fill=top, outline=edge, tags=tag)
        return
    cv.create_polygon(cx - k, cy - s / 2, cx, cy, cx, cy + s, cx - k, cy + s / 2,
                      fill="#7a4e2d", outline="#3b2412", tags=tag)
    cv.create_polygon(cx + k, cy - s / 2, cx, cy, cx, cy + s, cx + k, cy + s / 2,
                      fill="#5f3b21", outline="#3b2412", tags=tag)
    cv.create_polygon(cx - k, cy - s / 2, cx, cy, cx, cy + d, cx - k, cy - s / 2 + d,
                      fill="#4f9d3a", outline="#2d5a20", tags=tag)
    cv.create_polygon(cx + k, cy - s / 2, cx, cy, cx, cy + d, cx + k, cy - s / 2 + d,
                      fill="#3f8530", outline="#2d5a20", tags=tag)
    cv.create_polygon(cx, cy - s, cx + k, cy - s / 2, cx, cy, cx - k, cy - s / 2,
                      fill="#6cc84e", outline="#2d5a20", tags=tag)


# ───────────────────────── анимированный баннер ─────────────────────────
class Banner(Canvas):
    R = 20

    def __init__(self, master, height=200):
        super().__init__(master, height=height, highlightthickness=0, bd=0, bg=BG)
        self.w = self.h = 0
        self.t = 0.0
        self.particles = []
        self.sub_text = ""
        self.sub_id = None
        self.snow = False
        self.flakes = []
        self.greet = ""
        self.greet_id = None
        self.bind("<Configure>", self.on_resize)

    def on_resize(self, e):
        self.w, self.h = e.width, e.height
        self.rebuild()

    def rebuild(self):
        self.delete("all")
        w, h, r = self.w, self.h, self.R
        steps = 56
        for i in range(steps):
            col = to_hex(mix(GRAD_A, GRAD_B, i / (steps - 1)))
            self.create_rectangle(w * i / steps, 0, w * (i + 1) / steps + 1, h,
                                  fill=col, outline=col, tags="bg")
        # частицы
        self.particles = []
        light = mix(GRAD_B, (255, 255, 255), 0.5)
        for _ in range(38):
            s = random.choice([3, 4, 5, 6, 8])
            x, y = random.uniform(0, w), random.uniform(0, h)
            col = to_hex(mix(GRAD_B, light, random.uniform(0.2, 0.9)))
            item = self.create_rectangle(x, y, x + s, y + s, fill=col, outline="", tags="p")
            self.particles.append([item, x, y, s, random.uniform(0.25, 1.0), random.uniform(0, 6.28)])
        # снегопад
        self.flakes = []
        if self.snow:
            for _ in range(70):
                sz = random.choice([2, 2, 3, 3, 4, 5])
                x, y = random.uniform(0, w), random.uniform(0, h)
                it = self.create_oval(x, y, x + sz, y + sz, outline="", tags="snow",
                                      fill=random.choice(["#ffffff", "#e8f4ff", "#cfe6ff"]))
                self.flakes.append([it, x, y, sz, random.uniform(0.4, 1.4), random.uniform(0, 6.28)])
        # скруглённые углы
        for corner, centre, a0, a1 in [
            ((0, 0), (r, r), -90, -180), ((w, 0), (w - r, r), -90, 0),
            ((0, h), (r, h - r), 180, 90), ((w, h), (w - r, h - r), 0, 90)]:
            pts = list(corner)
            for i in range(13):
                a = math.radians(a0 + (a1 - a0) * i / 12)
                pts += [centre[0] + r * math.cos(a), centre[1] + r * math.sin(a)]
            self.create_polygon(*pts, fill=BG, outline=BG, tags="mask")
        # текст
        self.greet_id = self.create_text(38, h * 0.30, anchor="w", text=self.greet,
                                         fill=to_hex(mix(GRAD_B, (255, 255, 255), 0.8)),
                                         font=("Segoe UI", 13), tags="txt")
        self.create_text(36, h * 0.52, anchor="w", text=APP_NAME, fill="white",
                         font=("Segoe UI", 40, "bold"), tags="txt")
        self.sub_id = self.create_text(38, h * 0.80, anchor="w", text=self.sub_text,
                                       fill=to_hex(mix(GRAD_B, (255, 255, 255), 0.85)),
                                       font=("Segoe UI", 13), tags="txt")

    def set_subtitle(self, text):
        self.sub_text = text
        if self.sub_id:
            self.itemconfigure(self.sub_id, text=text)

    def set_greeting(self, text):
        self.greet = text
        if self.greet_id:
            self.itemconfigure(self.greet_id, text=text)

    def tick(self):
        if not self.w:
            return
        self.t += 0.04
        w, h = self.w, self.h
        for p in self.particles:
            p[2] -= p[4]
            p[1] += math.sin(self.t + p[5]) * 0.25
            if p[2] < -12:
                p[2], p[1] = h + 6, random.uniform(0, w)
            self.coords(p[0], p[1], p[2], p[1] + p[3], p[2] + p[3])
        for f in self.flakes:
            f[2] += f[4]
            f[1] += math.sin(self.t * 0.8 + f[5]) * 0.6
            if f[2] > h + 6:
                f[2], f[1] = -6, random.uniform(0, w)
            self.coords(f[0], f[1], f[2], f[1] + f[3], f[2] + f[3])
        self.delete("cube")
        bob = math.sin(self.t) * 7
        cx = w - 150
        self.create_oval(cx - 52, h * 0.80 - 8, cx + 52, h * 0.80 + 8,
                         fill=to_hex(mix(GRAD_A, (0, 0, 0), 0.4)), outline="", tags="cube")
        draw_cube(self, cx, h * 0.46 + bob, 54, "cube")
        draw_cube(self, w - 255, h * 0.62 - bob * 0.6, 26, "cube")
        self.tag_raise("mask")
        self.tag_raise("txt")


# ───────────────────────── главное окно ─────────────────────────
# MODRINTH-BEGIN
MOD_CATEGORIES = {
    "Все категории": None, "Оптимизация": "optimization", "Утилиты": "utility",
    "Приключения": "adventure", "Магия": "magic", "Технологии": "technology",
    "Декор": "decoration", "Мобы": "mobs", "Еда": "food", "Хранение": "storage",
    "Генерация мира": "worldgen", "Библиотеки": "library",
}
MOD_SORTS = {
    "Популярные": "downloads", "По релевантности": "relevance", "Новые": "newest",
    "Недавно обновлённые": "updated", "По подпискам": "follows",
}
USER_AGENT = f"{APP_NAME}/{APP_VERSION}"


def fmt_num(n):
    try:
        n = int(n)
    except Exception:
        return "0"
    if n >= 1_000_000:
        return f"{n / 1_000_000:.1f}M"
    if n >= 1_000:
        return f"{n / 1_000:.1f}K"
    return str(n)


def describe_error(exc):
    if isinstance(exc, urllib.error.HTTPError):
        if exc.code == 429:
            return "Modrinth просит подождать — слишком много запросов. Повторите через минуту."
        return f"Ошибка Modrinth (HTTP {exc.code})"
    if isinstance(exc, (urllib.error.URLError, TimeoutError, OSError)):
        return "Нет соединения с интернетом или Modrinth недоступен."
    if isinstance(exc, RuntimeError):
        return str(exc)
    return f"{type(exc).__name__}: {exc}"


def load_registry(mods_dir):
    """Список модов, установленных через лаунчер (чтобы знать названия и зависимости)."""
    try:
        data = json.loads((mods_dir / ".globalauncher.json").read_text(encoding="utf-8"))
    except Exception:
        data = {}
    if not isinstance(data.get("mods"), dict):
        data["mods"] = {}
    return data


def save_registry(mods_dir, reg):
    (mods_dir / ".globalauncher.json").write_text(
        json.dumps(reg, indent=2, ensure_ascii=False), encoding="utf-8")


def download_file(url, dest, sha1=None, progress=None):
    """Скачивает файл во временный .part, проверяет контрольную сумму и только потом кладёт на место."""
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    tmp = dest.with_name(dest.name + ".part")
    digest = hashlib.sha1()
    try:
        with urllib.request.urlopen(req, timeout=30) as r, open(tmp, "wb") as out:
            total = int(r.headers.get("Content-Length") or 0)
            done, last = 0, 0.0
            while True:
                chunk = r.read(65536)
                if not chunk:
                    break
                out.write(chunk)
                digest.update(chunk)
                done += len(chunk)
                now = time.perf_counter()
                if progress and now - last > 0.15:
                    last = now
                    progress(done, total)
        if sha1 and digest.hexdigest().lower() != sha1.lower():
            raise RuntimeError("Файл повреждён при скачивании (не совпала контрольная сумма)")
        os.replace(tmp, dest)
    finally:
        try:
            if tmp.exists():
                tmp.unlink()
        except Exception:
            pass


def open_path(path):
    path = str(path)
    if sys.platform == "win32":
        os.startfile(path)
    elif sys.platform == "darwin":
        subprocess.Popen(["open", path])
    else:
        subprocess.Popen(["xdg-open", path])


class Modrinth:
    """Минимальный клиент Modrinth API v2 (бесплатный, ключ не нужен)."""
    API = "https://api.modrinth.com/v2"

    @classmethod
    def get(cls, path, **params):
        url = cls.API + path + ("?" + urlencode(params) if params else "")
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
        with urllib.request.urlopen(req, timeout=15) as r:
            return json.loads(r.read().decode("utf-8"))

    @classmethod
    def search(cls, query, version, category, sort, offset, limit=20):
        facets = [["project_type:mod"], ["categories:fabric"], [f"versions:{version}"]]
        if category:
            facets.append([f"categories:{category}"])
        return cls.get("/search", query=query, facets=json.dumps(facets), index=sort,
                       offset=offset, limit=limit)

    @classmethod
    def versions(cls, pid, mc):
        return cls.get(f"/project/{pid}/version", loaders=json.dumps(["fabric"]),
                       game_versions=json.dumps([mc]))

    @classmethod
    def fabric_game_versions(cls, pid):
        """Все версии Minecraft, для которых у мода есть Fabric-сборка."""
        found = set()
        data = cls.get(f"/project/{pid}/version", loaders=json.dumps(["fabric"]), include_changelog="false")
        for v in data:
            found.update(v.get("game_versions") or [])
        return found

    @classmethod
    def version(cls, vid):
        return cls.get(f"/version/{vid}")

    @classmethod
    def project(cls, pid):
        return cls.get(f"/project/{pid}")


class NoVersionError(RuntimeError):
    """У мода нет файла под нужную версию Minecraft."""


def _is_installed(reg, mods_dir, pid):
    info = reg["mods"].get(pid)
    if not info:
        return False
    return (mods_dir / info["file"]).exists() or (mods_dir / (info["file"] + ".disabled")).exists()


def install_project(pid, title, mc, mods_dir, reg, installed, status=None, auto=False, depth=0, pinned=None):
    """Скачивает мод и все его обязательные зависимости (например, Fabric API)."""
    if depth > 4 or _is_installed(reg, mods_dir, pid):
        return
    if pinned is not None:
        ver = pinned
    else:
        vers = Modrinth.versions(pid, mc)
        if not vers:
            raise NoVersionError(f"Для «{title}» нет версии под Minecraft {mc} (Fabric)")
        ver = next((v for v in vers if v.get("version_type") == "release"), vers[0])

    for dep in ver.get("dependencies") or []:
        if dep.get("dependency_type") != "required":
            continue
        dpid, dver = dep.get("project_id"), None
        if dep.get("version_id"):
            try:
                dver = Modrinth.version(dep["version_id"])
                dpid = dver.get("project_id") or dpid
            except Exception:
                dver = None
        if not dpid or _is_installed(reg, mods_dir, dpid):
            continue
        try:
            dtitle = Modrinth.project(dpid).get("title") or dpid
        except Exception:
            dtitle = dpid
        install_project(dpid, dtitle, mc, mods_dir, reg, installed, status, True, depth + 1, dver)

    files = ver.get("files") or []
    f = next((x for x in files if x.get("primary")), files[0] if files else None)
    if not f:
        raise RuntimeError(f"У мода «{title}» нет файла для скачивания")
    name = Path(f["filename"]).name
    label = f"Скачивание: {title}"
    if status:
        status(label, 0, 0)
    download_file(f["url"], mods_dir / name, (f.get("hashes") or {}).get("sha1"),
                  (lambda d, t: status(label, d, t)) if status else None)
    reg["mods"][pid] = {"title": title, "file": name, "version": ver.get("version_number") or "",
                        "version_id": ver.get("id") or "", "auto": auto}
    save_registry(mods_dir, reg)
    installed.append((title, auto))


def repair_mods(mods_dir, mc, status=None):
    """Проверяет моды сборки: убирает битые файлы, докачивает потерянные, заменяет несовместимые
    с версией игры (а если замены нет — отключает, чтобы игра запустилась)."""
    res = {"checked": 0, "fixed": [], "disabled": [], "broken": [], "errors": []}
    if not mods_dir.exists():
        return res
    for part in mods_dir.glob("*.part"):
        try:
            part.unlink()
        except OSError:
            pass
    reg = load_registry(mods_dir)
    redo = {}  # pid -> (название, зависимость ли)

    # 1. повреждённые архивы
    for p in sorted(mods_dir.iterdir()):
        if not p.is_file() or not p.name.endswith((".jar", ".jar.disabled")):
            continue
        res["checked"] += 1
        try:
            with zipfile.ZipFile(p) as z:
                ok = z.testzip() is None
        except Exception:
            ok = False
        if ok:
            continue
        base = p.name[:-9] if p.name.endswith(".disabled") else p.name
        try:
            p.rename(p.with_name(p.name + ".broken"))  # убираем из загрузки, но файл не стираем
        except OSError:
            pass
        owner = next(((pid, i) for pid, i in reg["mods"].items() if i.get("file") == base), None)
        if owner:
            reg["mods"].pop(owner[0])
            redo[owner[0]] = (owner[1].get("title") or owner[0], owner[1].get("auto", False), owner[1].get("boost", False))
        else:
            res["broken"].append(base)

    # 2. файлы, которых нет на диске
    for pid, info in list(reg["mods"].items()):
        if not _is_installed(reg, mods_dir, pid):
            reg["mods"].pop(pid)
            redo[pid] = (info.get("title") or pid, info.get("auto", False), info.get("boost", False))

    # 3. совместимость с версией игры (одним запросом; отключённые вручную моды не трогаем)
    ids = {i["version_id"]: pid for pid, i in reg["mods"].items()
           if i.get("version_id") and (mods_dir / i["file"]).exists()}
    incompatible = []
    if ids:
        try:
            for v in Modrinth.get("/versions", ids=json.dumps(list(ids))):
                pid = ids.get(v.get("id"))
                if pid and not (mc in (v.get("game_versions") or []) and "fabric" in (v.get("loaders") or [])):
                    incompatible.append(pid)
        except Exception as exc:
            res["errors"].append("совместимость модов не проверена: " + describe_error(exc))

    installed = []
    for pid in incompatible:
        info = reg["mods"].pop(pid)
        title = info.get("title") or pid
        old = mods_dir / info["file"]
        try:
            install_project(pid, title, mc, mods_dir, reg, installed, status, info.get("auto", False))
            if info.get("boost"):
                reg["mods"][pid]["boost"] = True
            if reg["mods"][pid]["file"] != info["file"]:
                for f in (old, old.with_name(old.name + ".disabled")):
                    try:
                        f.unlink()
                    except OSError:
                        pass
            res["fixed"].append(f"{title}: обновлён под Minecraft {mc}")
        except NoVersionError:
            reg["mods"][pid] = info
            try:
                old.rename(old.with_name(old.name + ".disabled"))
            except OSError:
                pass
            res["disabled"].append(title)
        except Exception as exc:
            reg["mods"][pid] = info
            res["errors"].append(f"{title}: {describe_error(exc)}")

    # 4. восстановление повреждённых и потерянных
    for pid, (title, auto, boost) in redo.items():
        if pid in reg["mods"]:
            continue
        try:
            install_project(pid, title, mc, mods_dir, reg, installed, status, auto)
            if boost:
                reg["mods"][pid]["boost"] = True
            res["fixed"].append(f"{title}: восстановлен")
        except Exception as exc:
            res["errors"].append(f"{title}: {describe_error(exc)}")
    try:
        save_registry(mods_dir, reg)
    except Exception:
        pass
    return res
# MODRINTH-END


# BUILDS-BEGIN
BUILD_COLORS = ["#22c55e", "#38bdf8", "#a78bfa", "#fb923c", "#f472b6", "#f87171", "#facc15", "#2dd4bf"]
BUILD_ITEMS = ("mods", "config", "options.txt", "resourcepacks", "shaderpacks")
_TR = dict(zip("абвгдеёжзийклмнопрстуфхцчшщъыьэюя",
               ["a", "b", "v", "g", "d", "e", "e", "zh", "z", "i", "y", "k", "l", "m", "n", "o", "p", "r", "s",
                "t", "u", "f", "h", "c", "ch", "sh", "sch", "", "y", "", "e", "yu", "ya"]))


def slugify(text):
    """Название сборки -> безопасное имя папки (только латиница и цифры)."""
    out = "".join(_TR.get(ch, ch) for ch in text.lower())
    out = re.sub(r"[^a-z0-9]+", "-", out).strip("-")
    return out[:24] or "build"


def make_build(name, version, loader="Vanilla", color=None, ram=0, folder=None):
    bid = uuid.uuid4().hex[:8]
    if folder is None:
        folder = f"{slugify(name)}-{bid[:4]}"
    return {"id": bid, "name": name, "version": version, "loader": loader, "dir": folder,
            "ram": int(ram or 0), "color": color or BUILD_COLORS[0], "created": time.time(), "last_played": 0}


def build_folder(game_dir, b):
    """Папка сборки. Пустое поле dir — корень игры (так работала самая первая сборка)."""
    return game_dir / "instances" / b["dir"] if b.get("dir") else game_dir


def deletable_folder(game_dir, b):
    """Папка, которую можно удалить с диска. Корень игры и чужие папки не возвращаются никогда."""
    if not game_dir or not b.get("dir"):
        return None
    root = (game_dir / "instances").resolve()
    path = (game_dir / "instances" / b["dir"]).resolve()
    if path == root or root not in path.parents:
        return None
    return path


def copy_build_data(src, dst):
    """Копирует моды и настройки сборки (миры не копируются — они могут весить гигабайты)."""
    dst.mkdir(parents=True, exist_ok=True)
    for name in BUILD_ITEMS:
        a = src / name
        if a.is_dir():
            shutil.copytree(a, dst / name, dirs_exist_ok=True)
        elif a.is_file():
            shutil.copy2(a, dst / name)


def ago(ts):
    if not ts:
        return "ещё не запускалась"
    d = time.time() - ts
    if d < 60:
        return "только что"
    if d < 3600:
        return f"{int(d // 60)} мин. назад"
    if d < 86400:
        return f"{int(d // 3600)} ч. назад"
    days = int(d // 86400)
    if days == 1:
        return "вчера"
    if days < 30:
        return f"{days} дн. назад"
    return time.strftime("%d.%m.%Y", time.localtime(ts))


class LoaderState:
    """Загрузчик активной сборки (раньше это был выпадающий список на главной)."""

    def __init__(self, value="Vanilla"):
        self.value = value

    def get(self):
        return self.value

    def set(self, v):
        self.value = v


def make_chip(parent, text, color=None):
    return ctk.CTkLabel(parent, text=f" {text} ", font=("Segoe UI", 11, "bold"), text_color=color or MUTED,
                        fg_color=PANEL, corner_radius=8, height=26)
# BUILDS-END


# FPS-BEGIN
# (slug на Modrinth, название, описание, включён по умолчанию)
FPS_MODS = [
    ("sodium", "Sodium", "Современный движок отрисовки — главный источник прироста FPS.", True),
    ("lithium", "Lithium", "Оптимизирует игровую логику, физику и работу мира.", True),
    ("ferrite-core", "FerriteCore", "Заметно снижает потребление оперативной памяти.", True),
    ("entityculling", "Entity Culling", "Не рисует существ и блоки-сущности, скрытые за стенами.", True),
    ("immediatelyfast", "ImmediatelyFast", "Ускоряет отрисовку интерфейса, текста и мелких объектов.", True),
    ("modernfix", "ModernFix", "Быстрее запуск игры и меньше памяти.", True),
    ("dynamic-fps", "Dynamic FPS", "Снижает нагрузку, когда окно игры не в фокусе.", True),
    ("sodium-extra", "Sodium Extra", "Дополнительные настройки графики для Sodium.", True),
    ("c2me-fabric", "C2ME", "Ускоряет загрузку и генерацию чанков (меньше подвисаний при беге).", False),
]
FPS_OPTIONS = {"renderDistance": "8", "simulationDistance": "8", "graphicsMode": "0", "particles": "2",
               "entityShadows": "false", "enableVsync": "false", "maxFps": "260", "biomeBlendRadius": "1",
               "entityDistanceScaling": "0.75"}
FPS_JVM = ["-XX:+UseG1GC", "-XX:+ParallelRefProcEnabled", "-XX:MaxGCPauseMillis=200",
           "-XX:+UnlockExperimentalVMOptions", "-XX:+DisableExplicitGC", "-XX:G1NewSizePercent=30",
           "-XX:G1MaxNewSizePercent=40", "-XX:G1HeapRegionSize=8M", "-XX:G1ReservePercent=20",
           "-XX:InitiatingHeapOccupancyPercent=15", "-XX:SurvivorRatio=32", "-XX:+PerfDisableSharedMem",
           "-XX:MaxTenuringThreshold=1"]


def fps_jvm_args(existing):
    """JVM-флаги для плавной работы сборщика мусора. Если пользователь уже выбрал свой GC — не вмешиваемся."""
    if any(a.startswith(("-XX:+Use", "-XX:-Use")) and "GC" in a for a in existing):
        return []
    return list(FPS_JVM)


def apply_fps_options(path, values=None):
    """Выставляет облегчённые настройки графики в options.txt. Возвращает {ключ: прежнее значение или None}."""
    values = values or FPS_OPTIONS
    lines = path.read_text(encoding="utf-8").splitlines() if path.exists() else []
    backup, seen, out = {}, set(), []
    for line in lines:
        key, sep, val = line.partition(":")
        if sep and key in values:
            backup.setdefault(key, val)
            out.append(f"{key}:{values[key]}")
            seen.add(key)
        else:
            out.append(line)
    for key, val in values.items():
        if key not in seen:
            backup.setdefault(key, None)
            out.append(f"{key}:{val}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(out) + "\n", encoding="utf-8")
    return backup


def restore_fps_options(path, backup):
    """Возвращает прежние настройки. Значения, которые вы изменили сами после буста, не трогаются."""
    if not path.exists() or not backup:
        return 0
    out, n = [], 0
    for line in path.read_text(encoding="utf-8").splitlines():
        key, sep, val = line.partition(":")
        if sep and key in backup and val == FPS_OPTIONS.get(key):
            n += 1
            if backup[key] is not None:
                out.append(f"{key}:{backup[key]}")
            continue
        out.append(line)
    path.write_text("\n".join(out) + "\n", encoding="utf-8")
    return n
# FPS-END


class SoundManager:
    """Звуки интерфейса. Синтезируются кодом и кэшируются во временной папке —
    ничего скачивать не нужно."""
    RATE = 22050
    DUR = {"click": .09, "hover": .045, "page": .14, "play": .675, "success": .82,
           "error": .3, "notify": .46, "intro": 1.0, "land": .25, "ready": 1.07}
    LOW = ("click", "hover", "page")

    def __init__(self, enabled=True, volume=60):
        self.enabled = enabled
        self.volume = int(volume)
        self.dir = Path(tempfile.gettempdir()) / "globalauncher_sounds"
        self.files = {}
        self._last = {}
        self._busy_until = 0.0
        try:
            self.dir.mkdir(parents=True, exist_ok=True)
        except Exception:
            pass
        threading.Thread(target=self.generate, daemon=True).start()

    def tone(self, freq, dur, amp=0.5, decay=8.0, harmonics=((1, 1.0), (2, 0.35), (3, 0.12)),
             glide=None, attack=0.004):
        n = int(self.RATE * dur)
        norm = sum(a for _, a in harmonics)
        tail = max(1, int(0.006 * self.RATE))
        out, phase = [], 0.0
        for i in range(n):
            t = i / self.RATE
            f = freq if glide is None else freq + (glide - freq) * (i / n)
            phase += 2 * math.pi * f / self.RATE
            v = 0.0
            for hm, a in harmonics:
                v += a * math.sin(hm * phase)
            env = min(1.0, t / attack) * math.exp(-decay * t / dur)
            if n - i < tail:
                env *= (n - i) / tail
            out.append(v / norm * amp * env)
        return out

    def write(self, path, parts, vol):
        n = max(int(st * self.RATE) + len(smp) for st, smp in parts)
        buf = [0.0] * n
        for start, samples in parts:
            st = int(start * self.RATE)
            for i, v in enumerate(samples):
                buf[st + i] += v
        peak = max(max(abs(v) for v in buf), 1e-9)
        k = (1.0 / peak if peak > 1.0 else 1.0) * vol
        data = array.array("h", [int(clamp(v * k, -1.0, 1.0) * 32767) for v in buf])
        if sys.byteorder == "big":
            data.byteswap()
        tmp = path.with_suffix(".tmp")
        with wave.open(str(tmp), "wb") as wf:
            wf.setnchannels(1)
            wf.setsampwidth(2)
            wf.setframerate(self.RATE)
            wf.writeframes(data.tobytes())
        os.replace(tmp, path)

    def generate(self):
        try:
            vol = (self.volume / 100) ** 1.6
            tone = self.tone
            defs = [
                ("intro", lambda: [(0.0, tone(180, 1.0, amp=1.1, decay=1.2, glide=1100, attack=.45,
                                              harmonics=((1, 1.0), (2, .4), (3, .2))))]),
                ("land", lambda: [(0.0, tone(120, .25, amp=.8, decay=6, glide=55,
                                             harmonics=((1, 1.0), (2, .3))))]),
                ("ready", lambda: [(i * .09, tone(f, .8, amp=.32, decay=5))
                                   for i, f in enumerate((783.99, 987.77, 1174.66, 1567.98))]),
                ("click", lambda: [(0.0, tone(740, .09, amp=.5, decay=5))]),
                ("hover", lambda: [(0.0, tone(1500, .045, amp=.18, decay=5, harmonics=((1, 1.0),)))]),
                ("page", lambda: [(0.0, tone(420, .14, amp=.4, decay=4, glide=760,
                                             harmonics=((1, 1.0), (2, .2))))]),
                ("play", lambda: [(i * .075, tone(f, .45, amp=.45, decay=5))
                                  for i, f in enumerate((523.25, 659.25, 783.99, 1046.5))]),
                ("success", lambda: [(0.0, tone(f, .7, amp=.3, decay=5)) for f in (523.25, 659.25, 783.99)]
                                    + [(.12, tone(1046.5, .7, amp=.25, decay=5))]),
                ("error", lambda: [(0.0, tone(200, .3, amp=.5, decay=4, glide=140,
                                              harmonics=((1, 1.0), (2, .6), (3, .4), (5, .25))))]),
                ("notify", lambda: [(0.0, tone(880, .16, amp=.4, decay=4)),
                                    (.11, tone(1318.5, .35, amp=.4, decay=5))]),
            ]
            for name, build in defs:
                path = self.dir / f"{name}_{self.volume}.wav"
                if not path.exists():
                    self.write(path, build(), vol)
                self.files[name] = path
        except Exception:
            traceback.print_exc()

    def set_volume(self, v, then=None):
        self.volume = int(v)

        def work():
            self.generate()
            if then:
                then()
        threading.Thread(target=work, daemon=True).start()

    def play(self, name, min_gap=0.0):
        if not self.enabled or self.volume <= 0:
            return
        path = self.files.get(name)
        if not path or not path.exists():
            return
        now = time.perf_counter()
        low = name in self.LOW
        if low and now < self._busy_until:  # не перебиваем длинные звуки мелкими
            return
        if now - self._last.get(name, 0.0) < min_gap:
            return
        if name == "hover" and winsound is None:
            return
        self._last[name] = now
        if not low:
            self._busy_until = now + self.DUR.get(name, 0.5)
        try:
            if winsound:
                winsound.PlaySound(str(path), winsound.SND_FILENAME | winsound.SND_ASYNC)
            elif sys.platform == "darwin":
                subprocess.Popen(["afplay", str(path)], stdout=subprocess.DEVNULL,
                                 stderr=subprocess.DEVNULL)
            else:
                for player in ("paplay", "aplay"):
                    if shutil.which(player):
                        subprocess.Popen([player, str(path)], stdout=subprocess.DEVNULL,
                                         stderr=subprocess.DEVNULL)
                        break
        except Exception:
            pass


# ───────────────────────── анимации ─────────────────────────
def ease_out_back(x, c1=1.70158):
    c3 = c1 + 1
    return 1 + c3 * (x - 1) ** 3 + c1 * (x - 1) ** 2


def ease_in(x):
    return x * x * x


def shade(rgb, f):
    return tuple(min(255, max(0, c * f)) for c in rgb)


_GRASS = {"top": (108, 200, 78), "strip": (79, 157, 58), "dirt": (122, 78, 45)}
# (нормаль, вершины по кругу — у боковых граней первые две лежат на верхнем ребре, тип грани)
_FACES = [
    ((0, 1, 0), [(-1, 1, -1), (1, 1, -1), (1, 1, 1), (-1, 1, 1)], "top"),
    ((0, 0, 1), [(-1, 1, 1), (1, 1, 1), (1, -1, 1), (-1, -1, 1)], "side"),
    ((0, 0, -1), [(1, 1, -1), (-1, 1, -1), (-1, -1, -1), (1, -1, -1)], "side"),
    ((1, 0, 0), [(1, 1, 1), (1, 1, -1), (1, -1, -1), (1, -1, 1)], "side"),
    ((-1, 0, 0), [(-1, 1, -1), (-1, 1, 1), (-1, -1, 1), (-1, -1, -1)], "side"),
]
_TEX = [(0, 1, 0.86), (1, 3, 1.12), (2, 0, 0.86), (3, 2, 1.12), (1, 1, 1.1), (2, 3, 0.88), (0, 3, 1.1), (3, 0, 0.9)]
_LIGHT = (-0.35, 0.75, 0.55)


def draw_cube_3d(cv, cx, cy, s, tag, angle, color=None, tilt=0.5, texture=False):
    """Вращающийся блок с настоящей 3D-проекцией и освещением. Без цвета — блок травы."""
    if s < 1:
        return
    k = s * 0.7
    cs, sn, ct, st = math.cos(angle), math.sin(angle), math.cos(tilt), math.sin(tilt)

    def proj(v):
        x, y, z = v
        x1 = x * cs + z * sn
        z1 = -x * sn + z * cs
        return cx + x1 * k, cy - (y * ct - z1 * st) * k

    def flat(pts):
        return [c for pt in pts for c in pt]

    custom = bool(color and color.lower() != "#22c55e")
    base = from_hex(color) if custom else None
    for (nx, ny, nz), verts, kind in _FACES:
        n1x = nx * cs + nz * sn
        n1z = -nx * sn + nz * cs
        n2y = ny * ct - n1z * st
        n2z = ny * st + n1z * ct
        if n2z <= 0.02:  # грань смотрит от нас
            continue
        f = 0.5 + 0.62 * max(0.0, n1x * _LIGHT[0] + n2y * _LIGHT[1] + n2z * _LIGHT[2])
        strip = None
        if custom:
            main = shade(base, f * (1.1 if kind == "top" else 1.0))
        elif kind == "top":
            main = shade(_GRASS["top"], f)
        else:
            main = shade(_GRASS["dirt"], f)
            strip = shade(_GRASS["strip"], f)
        cv.create_polygon(*flat([proj(v) for v in verts]), fill=to_hex(main),
                          outline=to_hex(shade(main, 0.45)), tags=tag)
        if kind == "top" and texture:
            for i, j, m in _TEX:
                u0, v0 = -1 + 0.5 * i, -1 + 0.5 * j
                q = [proj((u0, 1, v0)), proj((u0 + .5, 1, v0)), proj((u0 + .5, 1, v0 + .5)), proj((u0, 1, v0 + .5))]
                cv.create_polygon(*flat(q), fill=to_hex(shade(main, m)), outline="", tags=tag)
        if strip is not None:
            v0, v1, v2, v3 = verts
            sv = [v0, v1] + [tuple(a[i] + (b[i] - a[i]) * 0.34 for i in range(3)) for a, b in ((v1, v2), (v0, v3))]
            cv.create_polygon(*flat([proj(v) for v in sv]), fill=to_hex(strip), outline="", tags=tag)


class Pill:
    """Плашка-«таблетка» с текстом: появляется с отскоком."""

    def __init__(self, cv, text, fg, fill, pt=11):
        self.cv, self.fg, self.fill = cv, from_hex(fg), from_hex(fill)
        fnt = tkfont.Font(family="Segoe UI", size=pt, weight="bold")
        self.w, self.h = fnt.measure(text) + 28, 32
        self.parts = [cv.create_oval(0, 0, 0, 0, fill=BG, outline="", state="hidden"),
                      cv.create_oval(0, 0, 0, 0, fill=BG, outline="", state="hidden"),
                      cv.create_rectangle(0, 0, 0, 0, fill=BG, outline="", state="hidden")]
        self.text = cv.create_text(0, 0, text=text, fill=BG, font=("Segoe UI", pt, "bold"), state="hidden")

    def update(self, cx, cy, p):
        cv = self.cv
        if p <= 0:
            for it in self.parts + [self.text]:
                cv.itemconfigure(it, state="hidden")
            return
        bg = from_hex(BG)
        y = cy + (1 - ease_out_back(p)) * 24
        w, h = self.w, self.h
        fc, tc = to_hex(mix(bg, self.fill, ease_out(p))), to_hex(mix(bg, self.fg, ease_out(p)))
        left, right, top, bot = cx - w / 2, cx + w / 2, y - h / 2, y + h / 2
        cv.coords(self.parts[0], left, top, left + h, bot)
        cv.coords(self.parts[1], right - h, top, right, bot)
        cv.coords(self.parts[2], left + h / 2, top, right - h / 2, bot)
        for it in self.parts:
            cv.itemconfigure(it, fill=fc, state="normal")
        cv.coords(self.text, cx, y)
        cv.itemconfigure(self.text, fill=tc, state="normal")


class Stage:
    """Основа полноэкранных анимаций: холст-«занавес» поверх окна приложения."""
    TOTAL = 4.0   # сколько длится сцена
    LIFT = 0.6    # занавес уезжает вверх
    DROP = 0.0    # занавес приезжает сверху (0 — сразу закрывает окно)
    RAYS = 14

    def __init__(self, app, on_done, accent=None):
        self.app, self.on_done = app, on_done
        self.accent = from_hex(accent or ACCENT)
        self.finished = False
        self.built = False
        self.fired = set()
        self.lift_t0 = None
        self.t0 = time.perf_counter()
        self.cv = Canvas(app, bg=BG, highlightthickness=0, bd=0)
        self.cv.place(x=0, y=-4000 if self.DROP else 0, relwidth=1, relheight=1)
        self.cv.tk.call("raise", str(self.cv))
        self.cv.focus_set()
        self.cv.bind("<Button-1>", self.skip)
        self.cv.bind("<Key>", self.skip)
        self.cv.after(16, self.frame)

    # ----- то, что реализуют сцены -----
    def build(self, w, h):
        raise NotImplementedError

    def scene(self, t, w, h):
        raise NotImplementedError

    # ----- управление -----
    def skip(self, _e=None):
        if self.lift_t0 is None and self.built and time.perf_counter() - self.t0 > self.DROP:
            self.lift_t0 = time.perf_counter()

    def finish(self):
        if self.finished:
            return
        self.finished = True
        try:
            self.cv.place_forget()
            self.cv.destroy()
        except Exception:
            pass
        self.on_done()

    def once(self, key, at, sound, t):
        if t >= at and key not in self.fired:
            self.fired.add(key)
            self.app.sound.play(sound)

    def frame(self):
        if self.finished:
            return
        try:
            cv = self.cv
            now = time.perf_counter()
            w, h = cv.winfo_width(), cv.winfo_height()
            if w < 100 or h < 100:  # окно ещё не отрисовано
                self.t0 = now
                cv.after(30, self.frame)
                return
            if not self.built:
                self.build(w, h)
                self.edge = cv.create_rectangle(0, 0, 0, 0, outline="", state="hidden",
                                                fill=to_hex(mix(self.accent, (255, 255, 255), 0.3)))
                self.built = True
                self.t0 = now
            t = now - self.t0
            self.scene(t, w, h)
            if self.lift_t0 is None and t >= self.TOTAL:
                self.lift_t0 = now
            y, glow_edge = 0, False
            if self.lift_t0 is not None:
                p = (now - self.lift_t0) / self.LIFT
                if p >= 1:
                    self.finish()
                    return
                y, glow_edge = -int(h * ease_in(p)), True
            elif t < self.DROP:
                y, glow_edge = -int(h * (1 - ease_out(clamp(t / self.DROP)))), True
            cv.coords(self.edge, 0, h - 4, w, h)
            cv.itemconfigure(self.edge, state="normal" if glow_edge else "hidden")
            cv.place(x=0, y=y, relwidth=1, relheight=1)
            cv.after(16, self.frame)
        except Exception:
            traceback.print_exc()
            self.finish()

    # ----- общие слои: лучи, свечение, частицы -----
    def build_backdrop(self, w, h, parts=44, flakes=0):
        cv, bg = self.cv, from_hex(BG)
        self.rays = [cv.create_polygon(0, 0, 0, 0, 0, 0, fill=BG, outline="") for _ in range(self.RAYS)]
        self.glow = [cv.create_oval(0, 0, 0, 0, fill=BG, outline="") for _ in range(22)]
        light = mix(self.accent, (255, 255, 255), 0.4)
        self.parts = []
        for _ in range(parts):
            sz = random.choice([2, 3, 4, 5, 6])
            x, y = random.uniform(0, w), random.uniform(0, h)
            col = to_hex(mix(bg, mix(self.accent, light, random.random()), random.uniform(0.25, 0.8)))
            self.parts.append([cv.create_rectangle(x, y, x + sz, y + sz, fill=col, outline=""),
                               x, y, sz, random.uniform(0.3, 1.2)])
        self.flakes = []
        for _ in range(flakes):
            sz = random.choice([2, 2, 3, 3, 4, 5])
            x, y = random.uniform(0, w), random.uniform(0, h)
            it = cv.create_oval(x, y, x + sz, y + sz, outline="",
                                fill=random.choice(["#ffffff", "#e8f4ff", "#cfe6ff"]))
            self.flakes.append([it, x, y, sz, random.uniform(0.5, 1.6), random.uniform(0, 6.28)])

    def glow_color(self, rx):
        """Цвет свечения на горизонтальном расстоянии rx от центра (чтобы вспышка сливалась с фоном)."""
        n = len(self.glow)
        k = n - math.ceil(max(rx, 1.0) / 25.5)
        if k < 0:
            return from_hex(BG)
        return mix(from_hex(BG), self.accent, 0.36 * ((min(k, n - 1) + 1) / n) ** 2.2 * self.glow_gain)

    def update_backdrop(self, t, w, h, cx, cy, gain):
        self.glow_gain = gain
        cv, bg, acc = self.cv, from_hex(BG), self.accent
        far = math.hypot(w, h)
        half = math.pi / self.RAYS * 0.42
        for i, item in enumerate(self.rays):
            a = t * 0.16 + i * 2 * math.pi / self.RAYS
            pulse = 0.55 + 0.45 * math.sin(t * 1.3 + i * 1.7)
            cv.coords(item, cx, cy, cx + far * math.cos(a - half), cy + far * math.sin(a - half),
                      cx + far * math.cos(a + half), cy + far * math.sin(a + half))
            cv.itemconfigure(item, fill=to_hex(mix(bg, acc, 0.11 * gain * pulse)))
        n = len(self.glow)
        for i, item in enumerate(self.glow):
            r = (n - i) * 17
            cv.coords(item, cx - r * 1.5, cy - r, cx + r * 1.5, cy + r)
            cv.itemconfigure(item, fill=to_hex(mix(bg, acc, 0.36 * ((i + 1) / n) ** 2.2 * gain)))
        for q in self.parts:
            q[2] -= q[4]
            if q[2] < -8:
                q[2], q[1] = h + 4, random.uniform(0, w)
            cv.coords(q[0], q[1], q[2], q[1] + q[3], q[2] + q[3])
        for f in self.flakes:
            f[2] += f[4]
            f[1] += math.sin(t * 0.9 + f[5]) * 0.6
            if f[2] > h + 6:
                f[2], f[1] = -6, random.uniform(0, w)
            cv.coords(f[0], f[1], f[2], f[1] + f[3], f[2] + f[3])

    # ----- буквы, выезжающие с отскоком -----
    def make_letters(self, text, split, pt, col_a, col_b):
        fnt = tkfont.Font(family="Segoe UI", size=pt, weight="bold")
        items = [self.cv.create_text(0, 0, text=ch, anchor="w", fill=BG, font=("Segoe UI", pt, "bold"),
                                     state="hidden") for ch in text]
        return {"items": items, "pos": [fnt.measure(text[:i]) for i in range(len(text))],
                "total": fnt.measure(text),
                "cols": [from_hex(col_a if i < split else col_b) for i in range(len(text))]}

    def update_letters(self, L, t, start, stagger, cx, y, shine=None):
        bg, cv = from_hex(BG), self.cv
        x0 = cx - L["total"] / 2
        for i, item in enumerate(L["items"]):
            p = clamp((t - start - i * stagger) / 0.5)
            if p <= 0:
                continue
            col = L["cols"][i]
            if shine is not None:
                col = mix(col, (255, 255, 255), 0.7 * max(0.0, 1 - abs(i - shine) / 2.4))
            cv.coords(item, x0 + L["pos"][i], y + (1 - ease_out_back(p)) * 30)
            cv.itemconfigure(item, fill=to_hex(mix(bg, col, ease_out(p))), state="normal")

    # ----- вспышка, волны удара, блик -----
    def build_impact(self):
        cv = self.cv
        self.flash = [cv.create_oval(0, 0, 0, 0, fill=BG, outline="", state="hidden") for _ in range(8)]
        self.glow_gain = 0.0
        self.rings = [cv.create_oval(0, 0, 0, 0, outline=BG, width=3, state="hidden") for _ in range(2)]
        self.flare = cv.create_line(0, 0, 0, 0, fill=BG, width=2, state="hidden")
        self.shadow = cv.create_oval(0, 0, 0, 0, fill="#05070a", outline="")

    def update_impact(self, q, cx, cy, ground):
        """q — секунды после удара (отрицательные — ещё не упал)."""
        cv, bg, acc = self.cv, from_hex(BG), self.accent
        bright = mix(acc, (255, 255, 255), 0.55)
        a = clamp(q / 0.45)
        n = len(self.flash)
        if q >= 0 and a < 1:
            r = 40 + 250 * ease_out(a)
            fade = (1 - a) ** 1.2
            for i, oval in enumerate(self.flash):  # эллипсы тех же пропорций, что и свечение: мягкий градиент
                w_i = (i + 1) / n
                ri = r * (1 - i / n)
                target = mix(acc, (255, 255, 255), 0.85 * w_i * w_i)
                col = mix(self.glow_color(1.5 * ri), target, min(1.0, w_i ** 1.4 * fade))
                cv.coords(oval, cx - ri * 1.5, cy - ri, cx + ri * 1.5, cy + ri)
                cv.itemconfigure(oval, fill=to_hex(col), state="normal")
        else:
            for oval in self.flash:
                cv.itemconfigure(oval, state="hidden")
        for i, ring in enumerate(self.rings):
            a = clamp((q - 0.1 * i) / 0.75)
            if q >= 0.1 * i and a < 1:
                r = 40 + (340 - 60 * i) * ease_out(a)
                cv.coords(ring, cx - r, ground - r * 0.27, cx + r, ground + r * 0.27)
                cv.itemconfigure(ring, outline=to_hex(mix(bright if i == 0 else acc, bg, a)), state="normal")
            else:
                cv.itemconfigure(ring, state="hidden")
        a = clamp(q / 0.4)
        if q >= 0 and a < 1:
            half = 440 * ease_out(a)
            cv.coords(self.flare, cx - half, cy, cx + half, cy)
            cv.itemconfigure(self.flare, fill=to_hex(mix((255, 255, 255), bg, a ** 0.7)), state="normal")
        else:
            cv.itemconfigure(self.flare, state="hidden")

    def update_shadow(self, cx, ground, grow):
        if grow <= 0.01:
            self.cv.itemconfigure(self.shadow, state="hidden")
            return
        rx, ry = 16 + 66 * grow, 3 + 12 * grow
        self.cv.coords(self.shadow, cx - rx, ground - ry, cx + rx, ground + ry)
        self.cv.itemconfigure(self.shadow, state="normal")


class Intro(Stage):
    """Заставка: пиксели слетаются в блок, блок вращается и «выстреливает», появляется название."""
    TOTAL = 4.5
    LIFT = 0.65
    T_SNAP = 1.05
    BAR_N = 24
    ORB = [(0.0, "#facc15"), (2.094, "#38bdf8"), (4.189, "#f472b6")]
    MSGS = [(0.0, "Запуск ядра…"), (0.25, "Загрузка ресурсов…"), (0.5, "Проверка Java…"),
            (0.75, "Подключение к Mojang…"), (0.97, "Готово!")]

    def __init__(self, app, on_done):
        super().__init__(app, on_done)

    def build(self, w, h):
        cv = self.cv
        self.build_backdrop(w, h, parts=44, flakes=50 if self.app.cfg["snow"] else 0)
        pal = [(108, 200, 78), (79, 157, 58), (122, 78, 45), (250, 204, 21), self.accent, (255, 255, 255)]
        self.pre_ring = cv.create_oval(0, 0, 0, 0, outline=BG, width=2, state="hidden")
        self.conv = []
        for _ in range(72):
            sz = random.choice([5, 6, 7, 8, 9, 10])
            self.conv.append({"r0": random.uniform(280, 600), "a0": random.uniform(0, 6.283),
                              "swirl": random.uniform(1.6, 3.4) * random.choice([-1, 1]), "sz": sz,
                              "col": random.choice(pal),
                              "trail": cv.create_line(0, 0, 0, 0, fill=BG, width=max(2, sz // 2), state="hidden"),
                              "item": cv.create_rectangle(0, 0, 0, 0, fill=BG, outline="", state="hidden")})
        self.core = cv.create_oval(0, 0, 0, 0, fill=BG, outline="", state="hidden")
        self.conv_hidden = True
        self.build_impact()
        self.letters = self.make_letters("GlobaLauncher", 5, 46, "#ffffff", ACCENT)
        self.line = cv.create_line(0, 0, 0, 0, fill=ACCENT, width=3, capstyle="round", state="hidden")
        self.sub = cv.create_text(0, 0, text=f"{greeting()}, {self.app.current_name()}", fill=BG,
                                  font=("Segoe UI", 13), state="hidden")
        self.segs = [cv.create_rectangle(0, 0, 0, 0, fill=CARD2, outline="") for _ in range(self.BAR_N)]
        self.bar_key = None
        self.status = cv.create_text(0, 0, anchor="w", text="", fill=MUTED, font=("Segoe UI", 11))
        self.pct = cv.create_text(0, 0, anchor="e", text="", fill=MUTED, font=("Segoe UI", 11))
        self.hint = cv.create_text(0, 0, anchor="se", text="Нажмите, чтобы пропустить", fill="#3a4152",
                                   font=("Segoe UI", 10))

    def scene(self, t, w, h):
        cv, acc, bg = self.cv, self.accent, from_hex(BG)
        cx, cy = w / 2, h * 0.38
        snap = self.T_SNAP
        self.once("i", 0.0, "intro", t)
        self.once("l", snap, "land", t)
        self.once("r", 3.75, "ready", t)
        gain = clamp((t - 0.25) / 1.1) * (0.85 + 0.15 * math.sin(t * 3.0))
        self.update_backdrop(t, w, h, cx, cy, gain)

        # пиксели по спирали стягиваются в центр
        p = clamp((t - 0.1) / (snap - 0.1))
        if 0.1 <= t < snap:
            e, e_prev = ease_in(p), ease_in(clamp(p - 0.08))
            self.conv_hidden = False
            for c in self.conv:
                r, a = c["r0"] * (1 - e), c["a0"] + c["swirl"] * (1 - e)
                x, y = cx + r * math.cos(a), cy + r * math.sin(a) * 0.75
                r0, a0 = c["r0"] * (1 - e_prev), c["a0"] + c["swirl"] * (1 - e_prev)
                px, py = cx + r0 * math.cos(a0), cy + r0 * math.sin(a0) * 0.75
                fade = clamp(p * 4)
                cv.coords(c["trail"], px + c["sz"] / 2, py + c["sz"] / 2, x + c["sz"] / 2, y + c["sz"] / 2)
                cv.itemconfigure(c["trail"], state="normal", fill=to_hex(mix(bg, c["col"], fade * 0.55)))
                cv.coords(c["item"], x, y, x + c["sz"], y + c["sz"])
                cv.itemconfigure(c["item"], state="normal", fill=to_hex(mix(bg, c["col"], fade)))
            rr = 20 + 560 * (1 - e)
            cv.coords(self.pre_ring, cx - rr, cy - rr * 0.75, cx + rr, cy + rr * 0.75)
            cv.itemconfigure(self.pre_ring, outline=to_hex(mix(bg, mix(acc, (255, 255, 255), 0.5), clamp(p * 1.5))),
                             state="normal")
            cr = 3 + 20 * p * p
            cv.coords(self.core, cx - cr, cy - cr, cx + cr, cy + cr)
            cv.itemconfigure(self.core, fill=to_hex(mix(bg, (255, 255, 255), clamp(p * 1.4))), state="normal")
        elif not self.conv_hidden:
            self.conv_hidden = True
            for c in self.conv:
                cv.itemconfigure(c["item"], state="hidden")
                cv.itemconfigure(c["trail"], state="hidden")
            cv.itemconfigure(self.pre_ring, state="hidden")
            cv.itemconfigure(self.core, state="hidden")

        ground = cy + 112
        self.update_impact(t - snap, cx, cy, ground)
        pop = clamp((t - snap) / 0.6)
        self.update_shadow(cx, ground, ease_out(pop))

        # блок и три маленьких кубика на орбитах
        cv.delete("cube")
        sc = ease_out_back(pop) if t >= snap else 0.0
        spin = 6 * math.pi * (1 - ease_out(clamp((t - snap) / 1.5)))
        angle = 0.7 + 0.55 * max(0.0, t - snap) + spin
        bob = math.sin(t * 2.1) * 5 if t > 1.7 else 0.0
        orbs = []
        for i, (ph, col) in enumerate(self.ORB):
            q = clamp((t - 1.55 - i * 0.12) / 0.5)
            if q > 0:
                a = ph + t * 1.25
                orbs.append((math.sin(a), cx + 195 * math.cos(a), cy + 16 + 42 * math.sin(a) + bob * 0.5,
                             18 * ease_out_back(q), col, t * 2.4 + i * 2))
        orbs.sort(key=lambda o: o[0])
        for z, x, y, sz, col, ang in orbs:
            if z < 0:
                draw_cube_3d(cv, x, y, sz, "cube", ang, col)
        if sc > 0.02:
            draw_cube_3d(cv, cx, cy + bob, 84 * sc, "cube", angle, None, 0.5, True)
        for z, x, y, sz, col, ang in orbs:
            if z >= 0:
                draw_cube_3d(cv, x, y, sz, "cube", ang, col)

        # название, подчёркивание, приветствие
        n = len(self.letters["items"])
        shine = (t - 2.8) / 0.9 * (n + 4) - 2 if 2.8 < t < 3.9 else None
        yt = h * 0.68
        self.update_letters(self.letters, t, 1.6, 0.05, cx, yt, shine)
        lw = 360 * ease_out(clamp((t - 2.45) / 0.55))
        if lw > 2:
            cv.coords(self.line, cx - lw / 2, yt + 46, cx + lw / 2, yt + 46)
            cv.itemconfigure(self.line, state="normal")
        sp = clamp((t - 2.75) / 0.6)
        if sp > 0:
            cv.coords(self.sub, cx, yt + 78)
            cv.itemconfigure(self.sub, fill=to_hex(mix(bg, from_hex(MUTED), sp)), state="normal")

        # шкала из блоков
        prog = ease_in_out(clamp((t - 0.4) / 3.3))
        lit = prog * self.BAR_N
        key = (int(lit), int((lit % 1) * 4))
        bw = self.BAR_N * 15 - 3
        bx, by = cx - bw / 2, h * 0.9
        if key != self.bar_key:
            self.bar_key = key
            head = mix(acc, (255, 255, 255), 0.45)
            for i, seg in enumerate(self.segs):
                if i < int(lit):
                    col = acc
                elif i == int(lit) and prog < 1:
                    col = mix(from_hex(CARD2), head, 0.35 + 0.65 * (lit % 1))
                else:
                    col = from_hex(CARD2)
                cv.coords(seg, bx + i * 15, by, bx + i * 15 + 12, by + 8)
                cv.itemconfigure(seg, fill=to_hex(col))
        cv.coords(self.status, bx, by - 20)
        cv.coords(self.pct, bx + bw, by - 20)
        cv.itemconfigure(self.status, text=[m for th, m in self.MSGS if prog >= th][-1])
        cv.itemconfigure(self.pct, text=f"{int(prog * 100)}%")
        cv.coords(self.hint, w - 18, h - 14)


class BuildReveal(Stage):
    """Появление новой сборки: блок цвета сборки падает, взрыв конфетти, название и плашки."""
    TOTAL = 3.9
    LIFT = 0.55
    DROP = 0.4
    T_LAND = 1.0

    def __init__(self, app, build, on_done):
        self.b = build
        super().__init__(app, on_done, accent=build.get("color") or ACCENT)

    def build(self, w, h):
        cv, b = self.cv, self.b
        self.build_backdrop(w, h, parts=36)
        pal = [self.accent, mix(self.accent, (255, 255, 255), 0.5), (255, 255, 255), (250, 204, 21),
               mix(self.accent, (0, 0, 0), 0.25)]
        self.conf = []
        for _ in range(120):
            self.conf.append({"a": random.uniform(-2.95, -0.2), "sp": random.uniform(240, 700),
                              "sz": random.choice([5, 6, 7, 8, 9, 11]), "col": random.choice(pal),
                              "life": random.uniform(1.4, 2.1),
                              "item": cv.create_rectangle(0, 0, 0, 0, fill=BG, outline="", state="hidden")})
        self.build_impact()
        name = b["name"]
        pt = 34 if len(name) <= 12 else max(20, 34 - (len(name) - 12))
        limit = w * 0.84
        while pt > 14 and tkfont.Font(family="Segoe UI", size=pt, weight="bold").measure(name) > limit:
            pt -= 2  # длинное название подгоняем под ширину окна
        fnt = tkfont.Font(family="Segoe UI", size=pt, weight="bold")
        shown, cut = name, len(name)
        while cut > 3 and fnt.measure(shown) > limit:  # совсем длинное — обрезаем с многоточием
            cut -= 2
            shown = name[:cut].rstrip() + "…"
        self.title = self.make_letters(shown, 0, pt, "#ffffff", "#ffffff")
        ram = b.get("ram") or self.app.cfg["ram"]
        self.pills = [Pill(cv, f"Minecraft {b['version']}", TEXT, CARD2),
                      Pill(cv, b["loader"], to_hex(mix(self.accent, (255, 255, 255), 0.35)), CARD2),
                      Pill(cv, f"{ram / 1024:.1f} ГБ ОЗУ", MUTED, CARD2)]
        self.badge = cv.create_oval(0, 0, 0, 0, fill=to_hex(mix(self.accent, (255, 255, 255), 0.25)),
                                    outline="", state="hidden")
        self.tick = cv.create_text(0, 0, text="✓", fill="#07130b", font=("Segoe UI", 17, "bold"), state="hidden")
        head = " ".join("СБОРКА СОЗДАНА")
        self.head = cv.create_text(0, 0, text=head, fill=BG, font=("Segoe UI", 12, "bold"), state="hidden")
        self.head_w = tkfont.Font(family="Segoe UI", size=12, weight="bold").measure(head)
        self.sparks = [cv.create_text(0, 0, text="✦", fill=BG, font=("Segoe UI", 14), state="hidden")
                       for _ in range(2)]
        self.hint = cv.create_text(0, 0, anchor="se", text="Нажмите, чтобы продолжить", fill="#3a4152",
                                   font=("Segoe UI", 10))

    def scene(self, t, w, h):
        cv, acc, bg = self.cv, self.accent, from_hex(BG)
        cx, cy = w / 2, h * 0.40
        land = self.T_LAND
        self.once("p", 0.05, "page", t)
        self.once("l", land, "land", t)
        self.once("r", 1.45, "ready", t)
        self.update_backdrop(t, w, h, cx, cy, clamp((t - 0.2) / 0.9))

        ground = cy + 112
        self.update_impact(t - land, cx, cy, ground)
        drop = clamp((t - 0.45) / (land - 0.45))
        self.update_shadow(cx, ground, ease_out(drop))

        # блок падает, вращаясь, и пружинит от удара
        cv.delete("cube")
        if t >= 0.45:
            y = -140 + (cy + 140) * ease_bounce(drop)
            q = max(0.0, t - land)
            size = 82 * (1 + 0.12 * math.exp(-8 * q) * math.sin(30 * q))
            angle = 0.6 + 0.5 * (t - 0.45) + 5 * math.pi * (1 - ease_out(clamp((t - 0.45) / 1.7)))
            bob = math.sin(t * 2.2) * 4 if t > 1.8 else 0.0
            draw_cube_3d(cv, cx, y + bob, size, "cube", angle, self.b.get("color"), 0.5, True)

        # конфетти
        q = t - land
        for c in self.conf:
            if q < 0 or q > c["life"]:
                if c.get("on"):
                    c["on"] = False
                    cv.itemconfigure(c["item"], state="hidden")
                continue
            c["on"] = True
            x = cx + c["sp"] * math.cos(c["a"]) * q
            y = cy + 40 + c["sp"] * math.sin(c["a"]) * q + 0.5 * 1100 * q * q
            f = q / c["life"]
            sz = c["sz"] * (1 - 0.5 * f)
            cv.coords(c["item"], x, y, x + sz, y + sz)
            cv.itemconfigure(c["item"], state="normal",
                             fill=to_hex(mix(from_hex(to_hex(c["col"])), bg, clamp((f - 0.6) / 0.4))))

        # галочка, заголовок, название, плашки
        bq = clamp((t - 1.55) / 0.45)
        if bq > 0:
            r = 26 * ease_out_back(bq)
            bx, by = cx + 108, cy - 86
            cv.coords(self.badge, bx - r, by - r, bx + r, by + r)
            cv.coords(self.tick, bx, by)
            cv.itemconfigure(self.badge, state="normal")
            cv.itemconfigure(self.tick, state="normal")
        hp = clamp((t - 0.95) / 0.5)
        if hp > 0:
            light = mix(acc, (255, 255, 255), 0.55)
            cv.coords(self.head, cx, h * 0.17)
            cv.itemconfigure(self.head, fill=to_hex(mix(bg, light, hp)), state="normal")
            for i, sp in enumerate(self.sparks):
                tw = 0.5 + 0.5 * math.sin(t * 5 + i * 2.4)
                cv.coords(sp, cx + (1 if i else -1) * (self.head_w / 2 + 30), h * 0.17)
                cv.itemconfigure(sp, fill=to_hex(mix(bg, light, hp * tw)), state="normal")
        stag = min(0.04, 0.9 / max(1, len(self.title["items"])))  # длинное имя не затягивает сцену
        self.update_letters(self.title, t, 1.25, stag, cx, h * 0.64)
        gap = 10
        total = sum(pl.w for pl in self.pills) + gap * (len(self.pills) - 1)
        x = cx - total / 2
        for i, pl in enumerate(self.pills):
            pl.update(x + pl.w / 2, h * 0.745, clamp((t - 1.85 - i * 0.14) / 0.45))
            x += pl.w + gap
        cv.coords(self.hint, w - 18, h - 14)


class ModInstallDialog(ctk.CTkToplevel):
    """Спрашивает, в какие сборки установить мод."""

    def __init__(self, master, title, entries, pre, note, path_fn, current, on_ok, on_cancel, on_new):
        super().__init__(master)
        self.title("Установка мода")
        self.geometry("600x720")
        self.minsize(560, 620)
        self.configure(fg_color=BG)
        self.transient(master)
        apply_icon(self)
        self.entries = {e["id"]: e for e in entries}
        self.order = [e["id"] for e in entries]
        self.path_fn, self.current = path_fn, current
        self.on_ok, self.on_cancel, self.on_new = on_ok, on_cancel, on_new
        self._done = False
        self.vars = {e["id"]: ctk.IntVar(value=1 if e["id"] == pre else 0) for e in entries}

        card = ctk.CTkFrame(self, fg_color=CARD, corner_radius=18, border_width=1, border_color=BORDER)
        card.pack(fill="both", expand=True, padx=16, pady=16)

        btns = ctk.CTkFrame(card, fg_color="transparent")
        btns.pack(side="bottom", fill="x", padx=22, pady=20)
        ctk.CTkButton(btns, text="Отмена", width=110, height=44, corner_radius=12, fg_color=PANEL,
                      hover_color=CARD2, border_width=1, border_color=BORDER,
                      command=self.cancel).pack(side="left")
        self.ok_btn = ctk.CTkButton(btns, text="Установить", height=44, corner_radius=12, fg_color=ACCENT,
                                    hover_color=ACCENT_HOVER, text_color="#07130b",
                                    font=("Segoe UI", 14, "bold"), command=self.confirm)
        self.ok_btn.pack(side="right")

        self.sel_sw = ctk.CTkSwitch(card, text="", progress_color=ACCENT)
        self.sel_sw.pack(side="bottom", anchor="w", padx=22, pady=(0, 8))
        self.path_lbl = ctk.CTkLabel(card, text="", font=("Consolas", 11), text_color=MUTED, anchor="w",
                                     justify="left", wraplength=520)
        self.path_lbl.pack(side="bottom", anchor="w", padx=22, pady=(6, 8))
        ctk.CTkButton(card, text="＋  Создать новую сборку под этот мод…", height=40, corner_radius=12,
                      fg_color=PANEL, hover_color=CARD2, border_width=1, border_color=BORDER,
                      font=("Segoe UI", 13), command=self.new_build).pack(side="bottom", fill="x",
                                                                          padx=22, pady=(0, 6))

        ctk.CTkLabel(card, text=f"🧩  {title}", font=("Segoe UI", 21, "bold"), text_color=TEXT, anchor="w",
                     wraplength=520, justify="left").pack(anchor="w", padx=22, pady=(20, 2))
        ctk.CTkLabel(card, text="В какие сборки установить мод? Можно выбрать несколько. "
                                "Сборки на Vanilla автоматически перейдут на Fabric — без него моды не работают.",
                     font=("Segoe UI", 12), text_color=MUTED, wraplength=520, justify="left",
                     anchor="w").pack(anchor="w", padx=22)
        if note:
            ctk.CTkLabel(card, text="⚠ " + note, font=("Segoe UI", 12), text_color=WARN, wraplength=520,
                         justify="left", anchor="w").pack(anchor="w", padx=22, pady=(8, 0))
        self.lst = ctk.CTkScrollableFrame(card, fg_color=PANEL, corner_radius=14)
        self.lst.pack(fill="both", expand=True, padx=22, pady=(12, 8))
        self.build_rows()

        first = self.selected()
        if first and first[0] != current:
            self.sel_sw.select()
        self.refresh()
        self.protocol("WM_DELETE_WINDOW", self.cancel)
        self.bind("<Escape>", lambda _e: self.cancel())
        self.bind("<Return>", lambda _e: self.confirm())
        self.after(200, lambda: (self.grab_set(), self.focus_force()))

    def build_rows(self):
        for bid in self.order:
            e = self.entries[bid]
            usable = e["ok"] and not e["has"]
            row = ctk.CTkFrame(self.lst, fg_color=CARD, corner_radius=12, border_width=1, border_color=BORDER)
            row.pack(fill="x", pady=4, padx=2)
            row.grid_columnconfigure(1, weight=1)
            cv = Canvas(row, width=40, height=40, bg=CARD, highlightthickness=0, bd=0)
            cv.grid(row=0, column=0, rowspan=2, padx=(12, 4), pady=8)
            draw_cube(cv, 20, 18, 14, "x", e.get("color"))
            cb = ctk.CTkCheckBox(row, text=e["name"], variable=self.vars[bid], command=self.refresh,
                                 checkbox_width=20, checkbox_height=20, fg_color=ACCENT,
                                 hover_color=ACCENT_HOVER, border_color=BORDER,
                                 text_color=TEXT if usable else MUTED, font=("Segoe UI", 14, "bold"))
            if not usable:
                cb.configure(state="disabled")
            cb.grid(row=0, column=1, sticky="w", padx=6, pady=(10, 0))
            ctk.CTkLabel(row, text=e["sub"], font=("Segoe UI", 11), text_color=MUTED, anchor="w").grid(
                row=1, column=1, sticky="w", padx=(34, 6), pady=(0, 10))
            if e["tags"]:
                ctk.CTkLabel(row, text="  ·  ".join(e["tags"]), font=("Segoe UI", 11),
                             text_color=ACCENT if usable else MUTED).grid(
                    row=0, column=2, rowspan=2, padx=12)

    def selected(self):
        return [bid for bid in self.order if self.vars[bid].get()
                and self.entries[bid]["ok"] and not self.entries[bid]["has"]]

    def refresh(self):
        sel = self.selected()
        n = len(sel)
        self.ok_btn.configure(state="normal" if n else "disabled",
                              text=f"Установить ({n})" if n > 1 else "Установить")
        if n == 1:
            self.path_lbl.configure(text="Папка модов: " + self.path_fn(sel[0]))
        elif n > 1:
            self.path_lbl.configure(text=f"Мод будет установлен в {n} сборок")
        else:
            self.path_lbl.configure(text="Выберите хотя бы одну сборку")
        if sel and sel[0] != self.current:
            name = self.entries[sel[0]]["name"]
            self.sel_sw.configure(text=f"Сделать «{name}» активной сборкой для запуска", state="normal")
        else:
            self.sel_sw.configure(text="Эта сборка уже активна" if sel else "", state="disabled")

    def confirm(self):
        sel = self.selected()
        if not sel or self._done:
            return
        flag = bool(self.sel_sw.get()) and sel[0] != self.current
        self._done = True
        self.destroy()
        self.on_ok(sel, flag)

    def new_build(self):
        if self._done:
            return
        self._done = True
        self.destroy()
        self.on_new()

    def cancel(self):
        if not self._done:
            self._done = True
            self.destroy()
            self.on_cancel()


class BuildDialog(ctk.CTkToplevel):
    """Создание и редактирование сборки."""

    def __init__(self, app, build, on_save, on_cancel=None, allowed=None, force_fabric=False):
        super().__init__(app)
        self.app, self.build, self.on_save, self.on_cancel = app, build, on_save, on_cancel
        self.allowed, self.force_fabric = allowed, force_fabric
        self._done = False
        self.title("Редактирование сборки" if build else "Новая сборка")
        self.geometry("560x780")
        self.minsize(520, 720)
        self.configure(fg_color=BG)
        self.transient(app)
        apply_icon(self)

        order = {v["id"]: i for i, v in enumerate(app.all_versions)}
        if build:
            self.version = build["version"]
        elif allowed:
            cands = sorted(allowed, key=lambda v: (order.get(v, 10 ** 6), v))
            rel = [v for v in cands if re.fullmatch(r"\d+\.\d+(\.\d+)?", v)]
            self.version = app.version if app.version in allowed else (rel or cands)[0]
        else:
            self.version = app.version or (app.version_ids[0] if app.version_ids else "")
        self.start_version = self.version
        self.start_loader = build["loader"] if build else "Vanilla"
        self.color = (build or {}).get("color") or BUILD_COLORS[len(app.cfg["builds"]) % len(BUILD_COLORS)]

        card = ctk.CTkFrame(self, fg_color=CARD, corner_radius=18, border_width=1, border_color=BORDER)
        card.pack(fill="both", expand=True, padx=16, pady=16)

        btns = ctk.CTkFrame(card, fg_color="transparent")
        btns.pack(side="bottom", fill="x", padx=22, pady=20)
        ctk.CTkButton(btns, text="Отмена", width=110, height=44, corner_radius=12, fg_color=PANEL,
                      hover_color=CARD2, border_width=1, border_color=BORDER,
                      command=self.cancel).pack(side="left")
        ctk.CTkButton(btns, text="Сохранить" if build else "Создать сборку", height=44, corner_radius=12,
                      fg_color=ACCENT, hover_color=ACCENT_HOVER, text_color="#07130b",
                      font=("Segoe UI", 14, "bold"), command=self.save).pack(side="right")

        ctk.CTkLabel(card, text="✏  Редактирование сборки" if build else "📦  Новая сборка",
                     font=("Segoe UI", 21, "bold"), text_color=TEXT).pack(anchor="w", padx=22, pady=(20, 0))

        def section(text):
            ctk.CTkLabel(card, text=text, font=("Segoe UI", 10, "bold"), text_color=MUTED).pack(
                anchor="w", padx=22, pady=(16, 4))

        section("НАЗВАНИЕ")
        self.name_entry = ctk.CTkEntry(card, height=42, corner_radius=12, fg_color=PANEL, border_color=BORDER,
                                       font=("Segoe UI", 14))
        self.name_entry.insert(0, build["name"] if build else f"Сборка {len(app.cfg['builds']) + 1}")
        self.name_entry.pack(fill="x", padx=22)

        section("ВЕРСИЯ MINECRAFT")
        self.ver_btn = ctk.CTkButton(card, text=f"{self.version or '—'}  ▾", height=42, anchor="w",
                                     corner_radius=12, fg_color=PANEL, hover_color=CARD2, border_width=1,
                                     border_color=BORDER, text_color=TEXT, font=("Segoe UI", 14),
                                     command=self.pick_version)
        self.ver_btn.pack(fill="x", padx=22)

        section("ЗАГРУЗЧИК")
        self.loader_seg = ctk.CTkSegmentedButton(
            card, values=["Vanilla", "Fabric"], height=38, selected_color=ACCENT,
            selected_hover_color=ACCENT_HOVER, unselected_color=PANEL, unselected_hover_color=CARD2,
            fg_color=PANEL, text_color=TEXT, font=("Segoe UI", 13, "bold"),
            command=lambda _v: self.refresh())
        self.loader_seg.set("Fabric" if force_fabric else self.start_loader)
        self.loader_seg.pack(fill="x", padx=22)
        if force_fabric:
            self.loader_seg.configure(state="disabled")
        ctk.CTkLabel(card, text="Fabric нужен для модов. Vanilla — чистая игра без модов.",
                     font=("Segoe UI", 11), text_color=MUTED).pack(anchor="w", padx=22, pady=(4, 0))
        self.hint = ctk.CTkLabel(card, text="", font=("Segoe UI", 12), text_color=WARN, wraplength=480,
                                 justify="left", anchor="w")
        self.hint.pack(anchor="w", padx=22, pady=(4, 0))

        section("ОПЕРАТИВНАЯ ПАМЯТЬ")
        ram = (build or {}).get("ram") or 0
        self.ram_sw = ctk.CTkSwitch(card, text=f"Общая настройка ({app.cfg['ram'] / 1024:.1f} ГБ)",
                                    progress_color=ACCENT, command=self.refresh)
        if not ram:
            self.ram_sw.select()
        self.ram_sw.pack(anchor="w", padx=22)
        self.ram_lbl = ctk.CTkLabel(card, text="", font=("Segoe UI", 13, "bold"), text_color=ACCENT)
        self.ram_lbl.pack(anchor="w", padx=22, pady=(6, 0))
        self.ram_slider = ctk.CTkSlider(card, from_=1024, to=app.max_ram,
                                        number_of_steps=max(1, (app.max_ram - 1024) // 512),
                                        progress_color=ACCENT, button_color=ACCENT,
                                        button_hover_color=ACCENT_HOVER, command=lambda _v: self.refresh())
        self.ram_slider.set(min(max(ram or app.cfg["ram"], 1024), app.max_ram))
        self.ram_slider.pack(fill="x", padx=22, pady=(4, 0))

        section("ЦВЕТ")
        row = ctk.CTkFrame(card, fg_color="transparent")
        row.pack(anchor="w", padx=22)
        self.swatches = {}
        for col in BUILD_COLORS:
            b = ctk.CTkButton(row, text="", width=32, height=32, corner_radius=16, fg_color=col,
                              hover_color=col, border_width=3 if col == self.color else 0, border_color=TEXT,
                              command=lambda c=col: self.set_color(c))
            b.pack(side="left", padx=(0, 8))
            self.swatches[col] = b

        self.refresh()
        self.protocol("WM_DELETE_WINDOW", self.cancel)
        self.bind("<Escape>", lambda _e: self.cancel())
        self.after(200, lambda: (self.grab_set(), self.focus_force(), self.name_entry.focus()))

    def pick_version(self):
        self.app.open_version_picker(on_choose=self.set_version, current=self.version,
                                     allowed=self.allowed, parent=self)

    def set_version(self, v):
        self.version = v
        self.ver_btn.configure(text=f"{v}  ▾")
        self.refresh()

    def set_color(self, c):
        self.color = c
        for k, b in self.swatches.items():
            b.configure(border_width=3 if k == c else 0)

    def ram_value(self):
        mb = int(round(self.ram_slider.get() / 512) * 512)
        return max(1024, min(mb, self.app.max_ram))

    def refresh(self):
        use_global = bool(self.ram_sw.get())
        self.ram_lbl.configure(text="используется общая настройка" if use_global
                               else f"{self.ram_value() / 1024:.1f} ГБ")
        self.ram_slider.configure(state="disabled" if use_global else "normal")
        hint = ""
        if self.build is not None:
            if self.version != self.start_version:
                hint = "Версия изменена: моды этой сборки могут не подойти новой версии игры."
            elif self.start_loader == "Fabric" and self.loader_seg.get() == "Vanilla":
                hint = "С Vanilla моды сборки не загружаются (файлы останутся в папке)."
        self.hint.configure(text=hint, text_color=WARN)

    def save(self):
        name = self.name_entry.get().strip()
        if not name:
            self.hint.configure(text="Введите название сборки", text_color=ERR)
            return
        if not self.version:
            self.hint.configure(text="Выберите версию Minecraft", text_color=ERR)
            return
        loader = self.loader_seg.get()
        ram = 0 if self.ram_sw.get() else self.ram_value()
        self._done = True
        self.destroy()
        if self.build is None:
            self.on_save(make_build(name, self.version, loader, self.color, ram), True)
        else:
            self.build.update(name=name, version=self.version, loader=loader, ram=ram, color=self.color)
            self.on_save(self.build, False)

    def cancel(self):
        if not self._done:
            self._done = True
            self.destroy()
            if self.on_cancel:
                self.on_cancel()


class RepairDialog(ctk.CTkToplevel):
    """Окно ремонта сборки: этапы, прогресс и итог."""
    ICON = {"wait": "○", "run": "◔", "ok": "✓", "warn": "⚠", "err": "✗"}

    def __init__(self, app, build, steps, heading="🔧  Ремонт сборки", window_title="Ремонт сборки"):
        super().__init__(app)
        self.app, self.build = app, build
        self.title(window_title)
        self.geometry("580x660")
        self.minsize(540, 600)
        self.configure(fg_color=BG)
        self.transient(app)
        apply_icon(self)
        self.p_progress = None
        self.p_status = None
        self._last = -1.0
        self._closed = False
        self.rows = {}

        card = ctk.CTkFrame(self, fg_color=CARD, corner_radius=18, border_width=1, border_color=BORDER)
        card.pack(fill="both", expand=True, padx=16, pady=16)

        btns = ctk.CTkFrame(card, fg_color="transparent")
        btns.pack(side="bottom", fill="x", padx=22, pady=20)
        ctk.CTkButton(btns, text="Закрыть", width=120, height=44, corner_radius=12, fg_color=PANEL,
                      hover_color=CARD2, border_width=1, border_color=BORDER,
                      command=self.close).pack(side="left")
        self.play_btn = ctk.CTkButton(btns, text="▶  Играть", width=160, height=44, corner_radius=12,
                                      fg_color=ACCENT, hover_color=ACCENT_HOVER, text_color="#07130b",
                                      font=("Segoe UI", 14, "bold"), command=self.play)

        self.summary = ctk.CTkLabel(card, text="", font=("Segoe UI", 13), text_color=TEXT, wraplength=510,
                                    justify="left", anchor="w")
        self.summary.pack(side="bottom", anchor="w", padx=22, pady=(8, 0))
        self.progress = ctk.CTkProgressBar(card, height=8, corner_radius=4, progress_color=ACCENT, fg_color=PANEL)
        self.progress.set(0)
        self.progress.pack(side="bottom", fill="x", padx=22, pady=(6, 0))
        self.status = ctk.CTkLabel(card, text="Начинаю…", font=("Segoe UI", 12), text_color=MUTED, anchor="w")
        self.status.pack(side="bottom", anchor="w", padx=22, pady=(10, 0))

        ctk.CTkLabel(card, text=heading, font=("Segoe UI", 22, "bold"), text_color=TEXT).pack(
            anchor="w", padx=22, pady=(20, 0))
        ctk.CTkLabel(card, text=f"«{build['name']}»  ·  Minecraft {build['version']}  ·  {build['loader']}",
                     font=("Segoe UI", 12), text_color=MUTED).pack(anchor="w", padx=22, pady=(0, 10))
        box = ctk.CTkScrollableFrame(card, fg_color="transparent")
        box.pack(fill="both", expand=True, padx=14, pady=(0, 4))
        for key, text in steps:
            row = ctk.CTkFrame(box, fg_color=PANEL, corner_radius=12)
            row.pack(fill="x", padx=8, pady=4)
            row.grid_columnconfigure(1, weight=1)
            icon = ctk.CTkLabel(row, text=self.ICON["wait"], width=34, font=("Segoe UI", 18, "bold"),
                                text_color=MUTED)
            icon.grid(row=0, column=0, rowspan=2, padx=(12, 4), pady=10)
            ctk.CTkLabel(row, text=text, font=("Segoe UI", 14, "bold"), text_color=TEXT, anchor="w").grid(
                row=0, column=1, sticky="w", pady=(10, 0))
            det = ctk.CTkLabel(row, text="ожидание", font=("Segoe UI", 11), text_color=MUTED, anchor="w",
                               wraplength=440, justify="left")
            det.grid(row=1, column=1, sticky="w", pady=(0, 10))
            self.rows[key] = (icon, det)

        self.protocol("WM_DELETE_WINDOW", self.close)
        self.after(90, self._tick)

    def set_step(self, key, state, detail=""):
        if self._closed or key not in self.rows:
            return
        icon, det = self.rows[key]
        color = {"wait": MUTED, "run": ACCENT, "ok": ACCENT, "warn": WARN, "err": ERR}[state]
        try:
            icon.configure(text=self.ICON[state], text_color=color)
            det.configure(text=detail or {"run": "выполняется…", "ok": "готово"}.get(state, ""),
                          text_color=ERR if state == "err" else MUTED)
        except Exception:
            pass

    def _tick(self):
        if self._closed:
            return
        try:
            if self.p_status is not None:
                self.status.configure(text=self.p_status)
                self.p_status = None
            pr = self.p_progress
            if pr is not None and abs(pr - self._last) >= 0.004:
                self._last = pr
                self.progress.set(max(0.0, min(1.0, pr)))
            self.after(90, self._tick)
        except Exception:
            pass

    def finish(self, summary, ok):
        if self._closed:
            return
        try:
            self.progress.set(1.0 if ok else self._last if self._last > 0 else 0)
            self.status.configure(text="Готово" if ok else "Завершено с замечаниями")
            self.summary.configure(text=summary, text_color=TEXT if ok else WARN)
            if ok:
                self.play_btn.pack(side="right")
        except Exception:
            pass

    def play(self):
        self.close()
        self.app.play_build(self.build)

    def close(self):
        self._closed = True
        try:
            self.destroy()
        except Exception:
            pass


class FpsBoostDialog(ctk.CTkToplevel):
    """FPS Boost: какие моды поставить и какие оптимизации включить."""

    def __init__(self, app, build, have, on_start, on_off):
        super().__init__(app)
        self.on_start, self.on_off = on_start, on_off
        enabled = bool(build.get("fps_boost"))
        self.title("FPS Boost")
        self.geometry("620x840")
        self.minsize(580, 740)
        self.configure(fg_color=BG)
        self.transient(app)
        apply_icon(self)
        self.vars = {slug: ctk.IntVar(value=1 if default else 0) for slug, _n, _d, default in FPS_MODS}

        card = ctk.CTkFrame(self, fg_color=CARD, corner_radius=18, border_width=1, border_color=BORDER)
        card.pack(fill="both", expand=True, padx=16, pady=16)

        btns = ctk.CTkFrame(card, fg_color="transparent")
        btns.pack(side="bottom", fill="x", padx=22, pady=20)
        ctk.CTkButton(btns, text="Отмена", width=100, height=44, corner_radius=12, fg_color=PANEL,
                      hover_color=CARD2, border_width=1, border_color=BORDER,
                      command=self.destroy).pack(side="left")
        if enabled:
            ctk.CTkButton(btns, text="Выключить", width=120, height=44, corner_radius=12, fg_color=PANEL,
                          hover_color="#4a1f24", border_width=1, border_color=BORDER,
                          command=self.off).pack(side="left", padx=(8, 0))
        ctk.CTkButton(btns, text="⚡  Обновить" if enabled else "⚡  Включить FPS Boost", height=44,
                      corner_radius=12, fg_color=ACCENT, hover_color=ACCENT_HOVER, text_color="#07130b",
                      font=("Segoe UI", 14, "bold"), command=self.go).pack(side="right")
        self.err = ctk.CTkLabel(card, text="", font=("Segoe UI", 12), text_color=ERR)
        self.err.pack(side="bottom", anchor="w", padx=22)

        opts = ctk.CTkFrame(card, fg_color="transparent")
        opts.pack(side="bottom", fill="x", padx=22, pady=(6, 4))
        self.jvm_sw = ctk.CTkSwitch(opts, text="Ускорить запуск Java (оптимальные JVM-флаги)",
                                    progress_color=ACCENT)
        if build.get("fps_jvm", True):
            self.jvm_sw.select()
        self.jvm_sw.pack(anchor="w", pady=4)
        self.gfx_sw = ctk.CTkSwitch(opts, text="Снизить графику: дальность 8 чанков, быстрая графика, "
                                               "минимум частиц, без VSync", progress_color=ACCENT)
        if build.get("fps_gfx", False):
            self.gfx_sw.select()
        self.gfx_sw.pack(anchor="w", pady=4)
        ctk.CTkLabel(opts, text="Графику можно вернуть: при выключении FPS Boost прежние значения "
                                "восстановятся (для версий 1.16 и новее).", font=("Segoe UI", 11),
                     text_color=MUTED, wraplength=520, justify="left", anchor="w").pack(anchor="w")

        ctk.CTkLabel(card, text="⚡  FPS Boost", font=("Segoe UI", 23, "bold"), text_color=TEXT).pack(
            anchor="w", padx=22, pady=(20, 0))
        ctk.CTkLabel(card, text=f"«{build['name']}»  ·  Minecraft {build['version']}", font=("Segoe UI", 12),
                     text_color=MUTED).pack(anchor="w", padx=22)
        ctk.CTkLabel(card, text=("Сейчас FPS Boost включён ✓. Можно обновить набор модов или выключить его."
                                 if enabled else
                                 "Лаунчер сам скачает моды, которые ускоряют игру, и настроит запуск. "
                                 "Лишнее можно снять галочкой."),
                     font=("Segoe UI", 12), text_color=ACCENT if enabled else MUTED, wraplength=530,
                     justify="left", anchor="w").pack(anchor="w", padx=22, pady=(8, 0))
        if build["loader"] != "Fabric":
            ctk.CTkLabel(card, text="⚠ Моды работают только с Fabric — сборка автоматически перейдёт на него.",
                         font=("Segoe UI", 12), text_color=WARN, wraplength=530, justify="left",
                         anchor="w").pack(anchor="w", padx=22, pady=(6, 0))

        lst = ctk.CTkScrollableFrame(card, fg_color=PANEL, corner_radius=14)
        lst.pack(fill="both", expand=True, padx=22, pady=(12, 8))
        for slug, name, desc, _default in FPS_MODS:
            row = ctk.CTkFrame(lst, fg_color=CARD, corner_radius=12, border_width=1, border_color=BORDER)
            row.pack(fill="x", pady=4, padx=2)
            row.grid_columnconfigure(0, weight=1)
            ctk.CTkCheckBox(row, text=name, variable=self.vars[slug], checkbox_width=20, checkbox_height=20,
                            fg_color=ACCENT, hover_color=ACCENT_HOVER, border_color=BORDER, text_color=TEXT,
                            font=("Segoe UI", 14, "bold")).grid(row=0, column=0, sticky="w", padx=12,
                                                                pady=(10, 0))
            ctk.CTkLabel(row, text=desc, font=("Segoe UI", 11), text_color=MUTED, wraplength=400,
                         justify="left", anchor="w").grid(row=1, column=0, sticky="w", padx=(40, 8),
                                                          pady=(0, 10))
            if name.lower() in have:
                ctk.CTkLabel(row, text="уже стоит", font=("Segoe UI", 11), text_color=ACCENT).grid(
                    row=0, column=1, rowspan=2, padx=12)
        self.bind("<Escape>", lambda _e: self.destroy())
        self.after(200, lambda: (self.grab_set(), self.focus_force()))

    def go(self):
        picks = [(slug, name) for slug, name, _d, _x in FPS_MODS if self.vars[slug].get()]
        jvm, gfx = bool(self.jvm_sw.get()), bool(self.gfx_sw.get())
        if not picks and not jvm and not gfx:
            self.err.configure(text="Выберите хотя бы один мод или оптимизацию")
            return
        self.destroy()
        self.on_start(picks, jvm, gfx)

    def off(self):
        self.destroy()
        self.on_off()


class BuildMenuDialog(ctk.CTkToplevel):
    """Меню сборки: скачать моды, играть, починить и другие действия."""

    def __init__(self, app, b):
        super().__init__(app)
        self.app, self.b = app, b
        self.title(f"Сборка «{b['name']}»")
        self.geometry("580x850")
        self.minsize(540, 760)
        self.configure(fg_color=BG)
        self.transient(app)
        apply_icon(self)

        card = ctk.CTkFrame(self, fg_color=CARD, corner_radius=18, border_width=1, border_color=BORDER)
        card.pack(fill="both", expand=True, padx=16, pady=16)

        ctk.CTkButton(card, text="Закрыть", height=40, corner_radius=12, fg_color=PANEL, hover_color=CARD2,
                      border_width=1, border_color=BORDER, command=self.destroy).pack(
            side="bottom", fill="x", padx=22, pady=(8, 20))

        head = ctk.CTkFrame(card, fg_color="transparent")
        head.pack(fill="x", padx=22, pady=(20, 0))
        cv = Canvas(head, width=88, height=88, bg=CARD, highlightthickness=0, bd=0)
        cv.pack(side="left")
        draw_cube(cv, 44, 40, 31, "x", b.get("color"))
        info = ctk.CTkFrame(head, fg_color="transparent")
        info.pack(side="left", padx=(12, 0))
        ctk.CTkLabel(info, text=b["name"], font=("Segoe UI", 23, "bold"), text_color=TEXT, anchor="w").pack(
            anchor="w")
        chips = ctk.CTkFrame(info, fg_color="transparent")
        chips.pack(anchor="w", pady=(4, 0))
        ram = b.get("ram") or app.cfg["ram"]
        make_chip(chips, f"Minecraft {b['version']}", TEXT).pack(side="left", padx=(0, 6))
        make_chip(chips, b["loader"], ACCENT if b["loader"] == "Fabric" else MUTED).pack(side="left", padx=(0, 6))
        make_chip(chips, f"{ram / 1024:.1f} ГБ").pack(side="left")
        ctk.CTkLabel(info, text=f"Последний запуск: {ago(b.get('last_played'))}", font=("Segoe UI", 12),
                     text_color=MUTED).pack(anchor="w", pady=(6, 0))

        ctk.CTkButton(card, text="🧩    Скачать моды в сборку", height=58, corner_radius=14, fg_color=ACCENT,
                      hover_color=ACCENT_HOVER, text_color="#07130b", font=("Segoe UI", 17, "bold"),
                      command=lambda: self.run(app.open_mods_for)).pack(fill="x", padx=22, pady=(18, 8))
        boost_on = bool(b.get("fps_boost"))
        ctk.CTkButton(card, text="⚡    FPS Boost включён — настроить" if boost_on
                      else "⚡    Включить FPS Boost  (моды для буста FPS)",
                      height=50, corner_radius=14, fg_color=PANEL, hover_color=CARD2, border_width=2,
                      border_color=ACCENT, text_color=ACCENT, font=("Segoe UI", 15, "bold"),
                      command=lambda: self.run(app.open_fps_boost)).pack(fill="x", padx=22, pady=(0, 8))

        grid = ctk.CTkFrame(card, fg_color="transparent")
        grid.pack(fill="x", padx=18)
        grid.grid_columnconfigure((0, 1), weight=1)
        items = [("▶  Играть", app.play_build), ("🔧  Починить сборку", app.repair_build),
                 ("✏  Изменить", app.edit_build), ("📁  Открыть папку", app.open_build_folder),
                 ("⧉  Дублировать", app.duplicate_build), ("🗑  Удалить", app.delete_build)]
        for i, (text, fn) in enumerate(items):
            danger = text.startswith("🗑")
            ctk.CTkButton(grid, text=text, height=46, corner_radius=12, fg_color=PANEL,
                          hover_color="#4a1f24" if danger else CARD2, border_width=1, border_color=BORDER,
                          font=("Segoe UI", 13, "bold"), text_color=TEXT,
                          command=lambda f=fn: self.run(f)).grid(row=i // 2, column=i % 2, sticky="ew",
                                                                 padx=4, pady=4)

        top = ctk.CTkFrame(card, fg_color="transparent")
        top.pack(fill="x", padx=22, pady=(16, 4))
        self.mods_title = ctk.CTkLabel(top, text="МОДЫ В СБОРКЕ", font=("Segoe UI", 10, "bold"), text_color=MUTED)
        self.mods_title.pack(side="left")
        ctk.CTkButton(top, text="Управлять модами", height=26, width=140, corner_radius=8,
                      fg_color="transparent", hover_color=CARD2, text_color=ACCENT,
                      font=("Segoe UI", 12, "bold"), command=lambda: self.run(app.manage_mods)).pack(side="right")
        self.lst = ctk.CTkScrollableFrame(card, fg_color=PANEL, corner_radius=14)
        self.lst.pack(fill="both", expand=True, padx=22, pady=(0, 4))
        self.fill_mods()
        self.bind("<Escape>", lambda _e: self.destroy())
        self.after(200, lambda: (self.grab_set(), self.focus_force()))

    def run(self, fn):
        self.destroy()
        fn(self.b)

    def note(self, text):
        ctk.CTkLabel(self.lst, text=text, font=("Segoe UI", 12), text_color=MUTED, wraplength=460,
                     justify="center").pack(pady=24, padx=10)

    def fill_mods(self):
        b, app = self.b, self.app
        if b["loader"] != "Fabric":
            self.note("Эта сборка на Vanilla — моды не загружаются.\nПри установке мода она перейдёт на Fabric.")
            return
        if not app.game_dir:
            self.note("Папка игры ещё не выбрана.")
            return
        md = app.build_mods_dir(b)
        files = []
        if md.exists():
            files = sorted((p for p in md.iterdir() if p.is_file() and p.name.endswith((".jar", ".jar.disabled"))),
                           key=lambda p: p.name.lower())
        self.mods_title.configure(text=f"МОДЫ В СБОРКЕ  ·  {len(files)}")
        if not files:
            self.note("Модов пока нет.\nНажмите «Скачать моды в сборку».")
            return
        by_file = {v.get("file"): v for v in load_registry(md)["mods"].values()}
        for p in files[:80]:
            disabled = p.name.endswith(".disabled")
            base = p.name[:-9] if disabled else p.name
            info = by_file.get(base) or {}
            row = ctk.CTkFrame(self.lst, fg_color=CARD, corner_radius=10)
            row.pack(fill="x", pady=3, padx=2)
            ctk.CTkLabel(row, text=("⚡ " if info.get("boost") else "") + (info.get("title") or base[:-4])
                         + ("   (отключён)" if disabled else ""),
                         font=("Segoe UI", 13, "bold"), text_color=MUTED if disabled else TEXT,
                         anchor="w").pack(anchor="w", padx=12, pady=(8, 0))
            sub = base + ("   ·   зависимость" if info.get("auto") else "")
            ctk.CTkLabel(row, text=sub, font=("Segoe UI", 11), text_color=MUTED, anchor="w").pack(
                anchor="w", padx=12, pady=(0, 8))
        if len(files) > 80:
            self.note(f"…и ещё {len(files) - 80}")


class FolderDialog(ctk.CTkToplevel):
    """Окно выбора папки установки игры."""

    def __init__(self, master, initial, remember, on_ok, on_cancel, confirm_text):
        super().__init__(master)
        self.title("Папка установки")
        self.geometry("580x500")
        self.resizable(False, False)
        self.configure(fg_color=BG)
        self.transient(master)
        apply_icon(self)
        self.on_ok, self.on_cancel = on_ok, on_cancel
        self._done = False

        card = ctk.CTkFrame(self, fg_color=CARD, corner_radius=18, border_width=1, border_color=BORDER)
        card.pack(fill="both", expand=True, padx=16, pady=16)

        btns = ctk.CTkFrame(card, fg_color="transparent")
        btns.pack(side="bottom", fill="x", padx=22, pady=20)
        ctk.CTkButton(btns, text="Отмена", width=110, height=44, corner_radius=12, fg_color=PANEL,
                      hover_color=CARD2, border_width=1, border_color=BORDER,
                      command=self.cancel).pack(side="left")
        ctk.CTkButton(btns, text=confirm_text, height=44, corner_radius=12, fg_color=ACCENT,
                      hover_color=ACCENT_HOVER, text_color="#07130b", font=("Segoe UI", 14, "bold"),
                      command=self.confirm).pack(side="right")

        ctk.CTkLabel(card, text="📁  Куда установить игру?", font=("Segoe UI", 21, "bold"),
                     text_color=TEXT).pack(anchor="w", padx=22, pady=(20, 2))
        ctk.CTkLabel(card, text="Здесь будут храниться версии Minecraft, миры, моды и Java. "
                                "Понадобится около 1–2 ГБ свободного места.",
                     font=("Segoe UI", 12), text_color=MUTED, wraplength=500, justify="left",
                     anchor="w").pack(anchor="w", padx=22)

        row = ctk.CTkFrame(card, fg_color="transparent")
        row.pack(fill="x", padx=22, pady=(18, 6))
        self.entry = ctk.CTkEntry(row, height=42, corner_radius=12, fg_color=PANEL,
                                  border_color=BORDER, font=("Consolas", 12))
        self.entry.insert(0, initial)
        self.entry.pack(side="left", fill="x", expand=True)
        ctk.CTkButton(row, text="Обзор…", width=100, height=42, corner_radius=12, fg_color=ACCENT,
                      hover_color=ACCENT_HOVER, text_color="#07130b",
                      command=self.browse).pack(side="left", padx=(10, 0))

        self.info = ctk.CTkLabel(card, text="", font=("Segoe UI", 12), text_color=MUTED, anchor="w",
                                 wraplength=500, justify="left")
        self.info.pack(anchor="w", padx=22)

        self.remember = ctk.CTkCheckBox(card, text="Запомнить выбор и больше не спрашивать",
                                        checkbox_width=20, checkbox_height=20, fg_color=ACCENT,
                                        hover_color=ACCENT_HOVER, border_color=BORDER, text_color=TEXT)
        if remember:
            self.remember.select()
        self.remember.pack(anchor="w", padx=22, pady=(14, 0))

        self.entry.bind("<KeyRelease>", lambda _e: self.update_info())
        self.protocol("WM_DELETE_WINDOW", self.cancel)
        self.bind("<Escape>", lambda _e: self.cancel())
        self.update_info()
        self.after(200, lambda: (self.grab_set(), self.focus_force()))

    def update_info(self):
        raw = self.entry.get().strip()
        text, color = "", MUTED
        try:
            free = shutil.disk_usage(nearest_existing(raw)).free / 1024 ** 3
            text = f"Свободно на диске: {free:.1f} ГБ"
            if free < 2:
                text, color = "⚠ " + text + " — может не хватить места", WARN
        except Exception:
            pass
        if "appdata" in raw.lower() and "WindowsApps" in sys.executable:
            text += ("\n⚠ Python из Microsoft Store прячет папки в AppData от Проводника. "
                     "Лучше выбрать другое место, например D:\\Games.")
            color = WARN
        for warn in path_warnings(raw):
            text += "\n⚠ " + warn
            color = WARN
        self.info.configure(text=text, text_color=color)

    def browse(self):
        chosen = filedialog.askdirectory(parent=self, initialdir=str(nearest_existing(self.entry.get())),
                                         title="Выберите папку установки игры")
        if not chosen:
            return
        p = Path(chosen)
        try:
            non_empty = any(p.iterdir())
        except Exception:
            non_empty = False
        # не сваливаем файлы игры в чужую папку (Документы, Рабочий стол и т.п.)
        if non_empty and not (p / "versions").exists() and p.name.lower() != "globalauncher":
            p = p / "GlobaLauncher"
        self.entry.delete(0, "end")
        self.entry.insert(0, str(p))
        self.update_info()

    def confirm(self):
        raw = self.entry.get().strip()
        if not raw:
            self.info.configure(text="Укажите папку установки", text_color=ERR)
            return
        p = Path(os.path.expandvars(os.path.expanduser(raw)))
        if not p.is_absolute():
            self.info.configure(text="Укажите полный путь, например D:\\Games\\GlobaLauncher", text_color=ERR)
            return
        try:
            p.mkdir(parents=True, exist_ok=True)
            test = p / ".write_test"
            test.write_text("ok")
            test.unlink()
        except Exception as exc:
            self.info.configure(text=f"Нельзя использовать эту папку: {exc}", text_color=ERR)
            return
        self._done = True
        remember = bool(self.remember.get())
        self.destroy()
        self.on_ok(p, remember)

    def cancel(self):
        if not self._done:
            self._done = True
            self.destroy()
            self.on_cancel()


class GlobaLauncher(ctk.CTk):
    def __init__(self):
        super().__init__()
        self.title(f"{APP_NAME} {APP_VERSION}")
        self.geometry("1120x700")
        self.minsize(1000, 650)
        self.configure(fg_color=BG)
        apply_icon(self)

        self.cfg = CFG
        self.cfg["builds"] = list(self.cfg.get("builds") or [])
        self.q = queue.Queue()
        self.logq = queue.Queue()
        self._pending = {"status": None, "progress": None}
        self._last_prog = 0.0
        self._warned_path = False
        self.icon_pool = ThreadPoolExecutor(max_workers=4)
        self._icon_cache = {}
        self._installing = set()
        self.mod_buttons = {}
        self._mods_loaded_for = None
        self._mods_token = None
        self._more_btn = None
        self._search_job = None
        self._card_frames = {}
        self._reveal_active = False
        self.mods_offset = 0
        self.ms_login = None
        self.busy = False
        self.version = self.cfg["version"]
        self.game_dir = Path(self.cfg["game_dir"]) if self.cfg["game_dir"] else None
        self._dialog_open = False
        self.sound = SoundManager(self.cfg["sound"], self.cfg["sound_volume"])
        self._intro = bool(self.cfg["intro"])
        self._hover_btn = None
        self._vol_job = None
        self._logo_t = 0.0
        self.version_ids = []
        self.all_versions = []
        self.current_page = "play"
        self._toast = None
        self._avatar_token = None
        self._imgs = None

        self.total_ram = total_ram_mb()
        self.max_ram = max(2048, ((self.total_ram - 2048) // 512) * 512)
        self.rec_ram = min(self.max_ram, max(2048, int(round(self.total_ram / 2 / 512)) * 512))
        self.cfg["ram"] = int(min(max(int(self.cfg["ram"]), 1024), self.max_ram))

        self.loader_menu = LoaderState(self.cfg.get("loader") or "Vanilla")
        self.ensure_builds()
        self.build_layout()
        self.show_page("play")
        self.sync_build_state()
        self._bind_sounds()
        self.protocol("WM_DELETE_WINDOW", self.on_close)

        self._poll()
        self._animate()
        threading.Thread(target=self.load_versions, daemon=True).start()
        if self.cfg.get("ms_refresh_token") and CLIENT_ID:
            threading.Thread(target=self.refresh_microsoft, daemon=True).start()
        self.refresh_user_label()
        if self._intro:
            self.after(30, lambda: Intro(self, self.after_intro))

    # ───── потокобезопасные обновления интерфейса ─────
    def ui(self, fn):
        self.q.put(fn)

    def _poll(self):
        # не больше ~8 мс за проход, иначе интерфейс не успевает перерисоваться
        deadline = time.perf_counter() + 0.008
        try:
            while time.perf_counter() < deadline:
                fn = self.q.get_nowait()
                try:
                    fn()
                except Exception:
                    traceback.print_exc()
        except queue.Empty:
            pass
        try:
            self._flush_pending()
            self._flush_log()
        except Exception:
            traceback.print_exc()
        self.after(30, self._poll)

    def _flush_pending(self):
        """Берёт только самые свежие статус и прогресс — промежуточные значения не нужны."""
        st, self._pending["status"] = self._pending["status"], None
        if st is not None:
            self.status.configure(text=st)
        pr, self._pending["progress"] = self._pending["progress"], None
        if pr is not None and abs(pr - self._last_prog) >= 0.004:
            self.set_progress(pr)

    def _flush_log(self):
        """Выводит строки лога пачкой, а не по одной."""
        items = []
        try:
            while len(items) < 300:
                items.append(self.logq.get_nowait())
        except queue.Empty:
            pass
        if not items:
            return
        self.log.configure(state="normal")
        for text, level in items:
            self.log.insert("end", text + "\n", level)
        lines = int(self.log.index("end-1c").split(".")[0])
        if lines > 2500:
            self.log.delete("1.0", f"{lines - 2000}.0")
        self.log.see("end")
        self.log.configure(state="disabled")

    def _animate(self):
        if not self._intro and self.state() != "iconic":
            if self.current_page == "play":
                self.banner.tick()
            self._logo_t += 0.06
            self.logo_cv.delete("c")
            draw_cube(self.logo_cv, 23, 20 + math.sin(self._logo_t) * 2.5, 17, "c")
        self.after(40, self._animate)

    # ───── конфиг ─────
    def save_config(self):
        self.cfg["username"] = self.name_entry.get().strip() or self.cfg["username"] or "Player"
        self.cfg["version"] = self.version
        self.cfg["loader"] = self.loader_menu.get()
        self.cfg["java_path"] = self.java_entry.get().strip()
        self.cfg["jvm_args"] = self.jvm_entry.get().strip()
        self.cfg["show_snapshots"] = bool(self.snap_switch.get())
        self.cfg["close_on_launch"] = bool(self.close_switch.get())
        self.cfg["fullscreen"] = bool(self.full_switch.get())
        self.cfg["ask_mod_version"] = bool(self.askmod_switch.get())
        self.cfg["ask_dir_each_time"] = bool(self.ask_switch.get())
        self.cfg["game_dir"] = str(self.game_dir) if self.game_dir else ""
        self.cfg["sound"] = bool(self.sound_switch.get())
        self.cfg["sound_volume"] = int(self.vol_slider.get())
        self.cfg["intro"] = bool(self.intro_switch.get())
        self.cfg["snow"] = bool(self.snow_switch.get())
        self.cfg["reveal"] = bool(self.reveal_switch.get())
        CONFIG_FILE.write_text(json.dumps(self.cfg, indent=2, ensure_ascii=False), encoding="utf-8")

    def on_close(self):
        try:
            self.icon_pool.shutdown(wait=False, cancel_futures=True)
        except Exception:
            pass
        try:
            self.save_config()
        except Exception:
            pass
        self.destroy()

    # ───── каркас ─────
    def build_layout(self):
        self.grid_columnconfigure(1, weight=1)
        self.grid_rowconfigure(0, weight=1)

        side = ctk.CTkFrame(self, width=236, corner_radius=0, fg_color=PANEL)
        side.grid(row=0, column=0, sticky="nsw")
        side.grid_propagate(False)

        logo = ctk.CTkFrame(side, fg_color="transparent")
        logo.pack(fill="x", padx=22, pady=(26, 26))
        self.logo_cv = cv = Canvas(logo, width=46, height=50, bg=PANEL, highlightthickness=0, bd=0)
        cv.pack(side="left")
        draw_cube(cv, 23, 20, 17, "c")
        box = ctk.CTkFrame(logo, fg_color="transparent")
        box.pack(side="left", padx=(8, 0))
        ctk.CTkLabel(box, text="Globa", font=("Segoe UI", 23, "bold"), text_color=TEXT).pack(anchor="w")
        ctk.CTkLabel(box, text="LAUNCHER", font=("Segoe UI", 11, "bold"), text_color=ACCENT).pack(anchor="w")

        self.nav = {}
        for key, text in [("play", "▶    Играть"), ("builds", "📦   Мои сборки"), ("mods", "🧩   Моды"), ("account", "👤   Аккаунт"),
                          ("settings", "⚙    Настройки"), ("about", "ⓘ    О лаунчере")]:
            row = ctk.CTkFrame(side, fg_color="transparent")
            row.pack(fill="x", padx=(0, 14), pady=2)
            strip = ctk.CTkFrame(row, width=4, height=26, corner_radius=2, fg_color="transparent")
            strip.pack(side="left", padx=(8, 6))
            btn = ctk.CTkButton(row, text=text, anchor="w", height=44, corner_radius=12,
                                fg_color="transparent", hover_color=CARD, text_color=TEXT,
                                font=("Segoe UI", 14), command=lambda k=key: self.show_page(k))
            btn.pack(side="left", fill="x", expand=True)
            self.nav[key] = (strip, btn)

        # профиль внизу
        prof = ctk.CTkFrame(side, fg_color=CARD, corner_radius=16, border_width=1, border_color=BORDER)
        prof.pack(side="bottom", fill="x", padx=14, pady=16)
        self.side_avatar = ctk.CTkLabel(prof, text="", width=44, height=44)
        self.side_avatar.pack(side="left", padx=12, pady=12)
        info = ctk.CTkFrame(prof, fg_color="transparent")
        info.pack(side="left", fill="x", expand=True)
        self.side_name = ctk.CTkLabel(info, text="", font=("Segoe UI", 14, "bold"), text_color=TEXT, anchor="w")
        self.side_name.pack(anchor="w")
        self.side_mode = ctk.CTkLabel(info, text="", font=("Segoe UI", 11), text_color=MUTED, anchor="w")
        self.side_mode.pack(anchor="w")

        self.content = ctk.CTkFrame(self, fg_color="transparent")
        self.content.grid(row=0, column=1, sticky="nsew", padx=26, pady=24)
        self.content.grid_columnconfigure(0, weight=1)
        self.content.grid_rowconfigure(0, weight=1)

        self.pages = {"play": self.build_play_page(), "builds": self.build_builds_page(),
                      "mods": self.build_mods_page(),
                      "account": self.build_account_page(),
                      "settings": self.build_settings_page(), "about": self.build_about_page()}

    def show_page(self, key):
        self.current_page = key
        for k, page in self.pages.items():
            page.grid_forget()
            self.nav[k][0].configure(fg_color="transparent")
            self.nav[k][1].configure(fg_color="transparent")
        self.pages[key].grid(row=0, column=0, sticky="nsew")
        self.nav[key][0].configure(fg_color=ACCENT)
        self.nav[key][1].configure(fg_color=CARD)
        if key == "mods":
            self.on_mods_shown()
        elif key == "builds":
            self.builds_render()
        elif key == "play":
            self.refresh_play_card()

    def header(self, parent, title, sub):
        ctk.CTkLabel(parent, text=title, font=("Segoe UI", 26, "bold"), text_color=TEXT).pack(anchor="w")
        ctk.CTkLabel(parent, text=sub, font=("Segoe UI", 13), text_color=MUTED).pack(anchor="w", pady=(0, 6))

    def card(self, parent, title=None, sub=None):
        f = ctk.CTkFrame(parent, fg_color=CARD, corner_radius=18, border_width=1, border_color=BORDER)
        f.pack(fill="x", pady=(14, 0))
        if title:
            ctk.CTkLabel(f, text=title, font=("Segoe UI", 15, "bold"), text_color=TEXT).pack(
                anchor="w", padx=22, pady=(18, 0 if sub else 10))
        if sub:
            ctk.CTkLabel(f, text=sub, font=("Segoe UI", 12), text_color=MUTED, justify="left",
                         wraplength=640, anchor="w").pack(anchor="w", padx=22, pady=(2, 10))
        return f

    # ───── страница «Играть» ─────
    def build_play_page(self):
        page = ctk.CTkFrame(self.content, fg_color="transparent")
        page.grid_columnconfigure(0, weight=1)
        page.grid_rowconfigure(2, weight=1)

        self.banner = Banner(page, height=200)
        self.banner.snow = bool(self.cfg["snow"])
        self.banner.grid(row=0, column=0, sticky="ew")

        bar = ctk.CTkFrame(page, fg_color=CARD, corner_radius=20, border_width=1, border_color=BORDER)
        bar.grid(row=1, column=0, sticky="ew", pady=16)
        bar.grid_columnconfigure(1, weight=1)

        self.play_cube = Canvas(bar, width=92, height=92, bg=CARD, highlightthickness=0, bd=0)
        self.play_cube.grid(row=0, column=0, padx=(22, 8), pady=18)

        info = ctk.CTkFrame(bar, fg_color="transparent")
        info.grid(row=0, column=1, sticky="w", padx=(6, 8), pady=14)
        ctk.CTkLabel(info, text="АКТИВНАЯ СБОРКА", font=("Segoe UI", 10, "bold"), text_color=MUTED).pack(anchor="w")
        self.play_name = ctk.CTkLabel(info, text="…", font=("Segoe UI", 24, "bold"), text_color=TEXT, anchor="w")
        self.play_name.pack(anchor="w")
        self.play_chips = ctk.CTkFrame(info, fg_color="transparent")
        self.play_chips.pack(anchor="w", pady=(4, 0))
        self.play_sub = ctk.CTkLabel(info, text="", font=("Segoe UI", 12), text_color=MUTED, anchor="w")
        self.play_sub.pack(anchor="w", pady=(4, 8))
        links = ctk.CTkFrame(info, fg_color="transparent")
        links.pack(anchor="w")
        ctk.CTkButton(links, text="⇄  Сменить сборку", height=32, width=160, corner_radius=10, fg_color=PANEL,
                      hover_color=CARD2, border_width=1, border_color=BORDER, font=("Segoe UI", 12),
                      command=self.open_build_picker).pack(side="left", padx=(0, 8))
        ctk.CTkButton(links, text="📦  Мои сборки", height=32, width=140, corner_radius=10, fg_color=PANEL,
                      hover_color=CARD2, border_width=1, border_color=BORDER, font=("Segoe UI", 12),
                      command=lambda: self.show_page("builds")).pack(side="left")

        nick = ctk.CTkFrame(bar, fg_color="transparent")
        nick.grid(row=0, column=2, padx=8)
        ctk.CTkLabel(nick, text="НИК", font=("Segoe UI", 10, "bold"), text_color=MUTED).pack(anchor="w")
        self.name_entry = ctk.CTkEntry(nick, width=160, height=44, corner_radius=12, fg_color=PANEL,
                                       border_color=BORDER, border_width=1, font=("Segoe UI", 14))
        self.name_entry.insert(0, self.cfg["username"])
        self.name_entry.pack()
        self.name_entry.bind("<Return>", lambda _e: self.on_name_change())
        self.name_entry.bind("<FocusOut>", lambda _e: self.on_name_change())

        self.play_btn = ctk.CTkButton(bar, text="ИГРАТЬ", width=200, height=68, corner_radius=18,
                                      font=("Segoe UI", 19, "bold"), fg_color=ACCENT,
                                      hover_color=ACCENT_HOVER, text_color="#07130b", command=self.on_play)
        self.play_btn.grid(row=0, column=3, padx=(8, 22), pady=18)
        for _w in (self.play_cube, self.play_name):
            _w.bind("<Button-1>", lambda _e: self.open_build_menu_current(), add="+")

        con = ctk.CTkFrame(page, fg_color=CARD, corner_radius=18, border_width=1, border_color=BORDER)
        con.grid(row=2, column=0, sticky="nsew")
        con.grid_columnconfigure(0, weight=1)
        con.grid_rowconfigure(1, weight=1)

        top = ctk.CTkFrame(con, fg_color="transparent")
        top.grid(row=0, column=0, sticky="ew", padx=20, pady=(16, 6))
        top.grid_columnconfigure(0, weight=1)
        self.status = ctk.CTkLabel(top, text="Готов к запуску", anchor="w", text_color=TEXT,
                                   font=("Segoe UI", 13, "bold"))
        self.status.grid(row=0, column=0, sticky="w")
        self.pct = ctk.CTkLabel(top, text="", text_color=MUTED, font=("Segoe UI", 12))
        self.pct.grid(row=0, column=1, sticky="e")
        self.progress = ctk.CTkProgressBar(top, height=8, corner_radius=4, progress_color=ACCENT,
                                           fg_color=PANEL)
        self.progress.set(0)
        self.progress.grid(row=1, column=0, columnspan=2, sticky="ew", pady=(8, 0))

        self.log = ctk.CTkTextbox(con, fg_color=PANEL, text_color="#c9d1d9", font=("Consolas", 12),
                                  corner_radius=12, border_width=1, border_color=BORDER)
        self.log.grid(row=1, column=0, sticky="nsew", padx=20, pady=(8, 20))
        for tag, color in [("dim", "#6b7280"), ("err", ERR), ("warn", WARN), ("ok", ACCENT)]:
            self.log.tag_config(tag, foreground=color)
        self.log.configure(state="disabled")
        self.log_write(f"{APP_NAME} {APP_VERSION} · " + (f"папка игры: {self.game_dir}" if self.game_dir else "папку установки выберем при первом запуске"), "dim")
        self.log_write(f"ОЗУ компьютера: {self.total_ram / 1024:.1f} ГБ · рекомендуем выделить "
                       f"{self.rec_ram / 1024:.1f} ГБ", "dim")
        return page

    def update_subtitle(self):
        if not hasattr(self, "banner"):
            return
        b = self.current_build()
        if not b:
            self.banner.set_subtitle("Создайте сборку, чтобы начать играть")
        else:
            ram = b.get("ram") or self.cfg["ram"]
            self.banner.set_subtitle(
                f"{b['name']}  ·  Minecraft {b['version']}  ·  {b['loader']}  ·  {ram / 1024:.1f} ГБ ОЗУ")
        self.refresh_play_card()

    # ───── сборки: данные ─────
    def persist(self):
        if not hasattr(self, "pages"):
            return
        try:
            self.save_config()
        except Exception:
            traceback.print_exc()

    def get_build(self, bid):
        return next((b for b in self.cfg["builds"] if b["id"] == bid), None)

    def current_build(self):
        return self.get_build(self.cfg.get("selected_build"))

    def build_dir(self, b):
        return build_folder(self.game_dir, b)

    def build_mods_dir(self, b):
        return build_folder(self.game_dir, b) / "mods"

    def count_mods(self, b):
        if not self.game_dir:
            return 0
        try:
            d = self.build_mods_dir(b)
            return len(list(d.glob("*.jar"))) if d.exists() else 0
        except Exception:
            return 0

    def ordered_builds(self):
        sel = self.cfg.get("selected_build")
        return sorted(self.cfg["builds"], key=lambda b: (b["id"] != sel, -(b.get("last_played") or 0),
                                                         -(b.get("created") or 0)))

    def ensure_builds(self):
        """Первая сборка создаётся из прежних настроек (так ничего не теряется после обновления)."""
        builds = self.cfg["builds"]
        if not builds:
            version = self.cfg.get("version") or (self.version_ids[0] if self.version_ids else "")
            if version:
                loader = self.cfg.get("loader") or "Vanilla"
                folder = f"{version}-fabric" if loader == "Fabric" else ""
                builds.append(make_build("Основная", version, loader, BUILD_COLORS[0], 0, folder))
                self.persist()
        if builds and not self.get_build(self.cfg.get("selected_build")):
            self.cfg["selected_build"] = builds[0]["id"]
        self.sync_build_state()

    def sync_build_state(self):
        """Приводит интерфейс в соответствие с активной сборкой."""
        b = self.current_build()
        self.version = b["version"] if b else ""
        self.loader_menu.set(b["loader"] if b else "Vanilla")
        self.update_subtitle()
        if hasattr(self, "mods_ctx"):
            self.mods_refresh_header()
        if hasattr(self, "builds_list"):
            self.builds_render()

    def select_build(self, bid):
        if not self.get_build(bid):
            return
        self.cfg["selected_build"] = bid
        self.sync_build_state()
        if self.current_page == "mods":
            self.on_mods_shown()
        self.persist()

    # ───── сборки: главная страница ─────
    def refresh_play_card(self):
        if not hasattr(self, "play_name"):
            return
        b = self.current_build()
        cv = self.play_cube
        cv.delete("all")
        for w in self.play_chips.winfo_children():
            w.destroy()
        if not b:
            draw_cube(cv, 46, 42, 32, "x", "#4b5563")
            self.play_name.configure(text="Сборок пока нет")
            self.play_sub.configure(text="Создайте первую на странице «Мои сборки»")
            return
        draw_cube(cv, 46, 42, 32, "x", b.get("color"))
        self.play_name.configure(text=b["name"])
        self.play_sub.configure(text=f"Последний запуск: {ago(b.get('last_played'))}")
        ram = b.get("ram") or self.cfg["ram"]
        make_chip(self.play_chips, f"Minecraft {b['version']}", TEXT).pack(side="left", padx=(0, 6))
        make_chip(self.play_chips, b["loader"], ACCENT if b["loader"] == "Fabric" else MUTED).pack(
            side="left", padx=(0, 6))
        if b["loader"] == "Fabric":
            make_chip(self.play_chips, f"🧩 {self.count_mods(b)}").pack(side="left", padx=(0, 6))
        if b.get("fps_boost"):
            make_chip(self.play_chips, "⚡ FPS Boost", "#facc15").pack(side="left", padx=(0, 6))
        make_chip(self.play_chips, f"{ram / 1024:.1f} ГБ").pack(side="left")

    # ───── сборки: страница «Мои сборки» ─────
    def build_builds_page(self):
        page = ctk.CTkFrame(self.content, fg_color="transparent")
        page.grid_columnconfigure(0, weight=1)
        page.grid_rowconfigure(1, weight=1)
        head = ctk.CTkFrame(page, fg_color="transparent")
        head.grid(row=0, column=0, sticky="ew", pady=(0, 10))
        ctk.CTkLabel(head, text="Мои сборки", font=("Segoe UI", 26, "bold"), text_color=TEXT).pack(anchor="w")
        self.builds_sub = ctk.CTkLabel(head, text="", font=("Segoe UI", 13), text_color=MUTED)
        self.builds_sub.pack(anchor="w")
        ctk.CTkButton(head, text="＋  Новая сборка", height=42, corner_radius=12, fg_color=ACCENT,
                      hover_color=ACCENT_HOVER, text_color="#07130b", font=("Segoe UI", 14, "bold"),
                      command=self.new_build).place(relx=1.0, rely=0.0, anchor="ne", y=4)
        self.builds_list = ctk.CTkScrollableFrame(page, fg_color="transparent")
        self.builds_list.grid(row=1, column=0, sticky="nsew")
        return page

    def builds_render(self):
        self._card_frames = {}
        for w in self.builds_list.winfo_children():
            w.destroy()
        builds = self.cfg["builds"]
        self.builds_sub.configure(
            text=f"Сборок: {len(builds)}  ·  нажмите на сборку, чтобы открыть меню" if builds
            else "Отдельные миры, моды и настройки для каждой сборки")
        if not builds:
            cv = Canvas(self.builds_list, width=140, height=120, bg=BG, highlightthickness=0, bd=0)
            cv.pack(pady=(50, 6))
            draw_cube(cv, 70, 58, 46, "x", "#4b5563")
            ctk.CTkLabel(self.builds_list, text="У вас пока нет сборок", font=("Segoe UI", 18, "bold"),
                         text_color=TEXT).pack()
            ctk.CTkLabel(self.builds_list, text="Сборка — это своя версия игры, свои моды, миры и настройки.",
                         font=("Segoe UI", 13), text_color=MUTED).pack(pady=(4, 16))
            ctk.CTkButton(self.builds_list, text="＋  Создать первую сборку", height=44, corner_radius=12,
                          fg_color=ACCENT, hover_color=ACCENT_HOVER, text_color="#07130b",
                          font=("Segoe UI", 14, "bold"), command=self.new_build).pack()
            return
        sel = self.cfg.get("selected_build")
        for b in self.ordered_builds():
            self.build_card(b, b["id"] == sel)

    def build_card(self, b, active):
        base_border = ACCENT if active else BORDER
        hover_border = ACCENT if active else to_hex(mix(from_hex(BORDER), from_hex(ACCENT), 0.55))
        f = ctk.CTkFrame(self.builds_list, fg_color=CARD, corner_radius=18, border_width=2 if active else 1,
                         border_color=base_border)
        f.pack(fill="x", pady=6, padx=(0, 6))
        f.grid_columnconfigure(1, weight=1)
        cv = Canvas(f, width=92, height=92, bg=CARD, highlightthickness=0, bd=0)
        cv.grid(row=0, column=0, rowspan=3, padx=(20, 10), pady=16)
        draw_cube(cv, 46, 42, 32, "x", b.get("color"))

        title = ctk.CTkFrame(f, fg_color="transparent")
        title.grid(row=0, column=1, sticky="w", pady=(16, 0))
        ctk.CTkLabel(title, text=b["name"], font=("Segoe UI", 18, "bold"), text_color=TEXT).pack(side="left")
        if active:
            ctk.CTkLabel(title, text="АКТИВНА", font=("Segoe UI", 10, "bold"), fg_color=ACCENT,
                         text_color="#07130b", corner_radius=8, width=74, height=22).pack(side="left", padx=10)

        chips = ctk.CTkFrame(f, fg_color="transparent")
        chips.grid(row=1, column=1, sticky="w", pady=(6, 0))
        ram = b.get("ram") or self.cfg["ram"]
        make_chip(chips, f"Minecraft {b['version']}", TEXT).pack(side="left", padx=(0, 6))
        make_chip(chips, b["loader"], ACCENT if b["loader"] == "Fabric" else MUTED).pack(side="left", padx=(0, 6))
        if b["loader"] == "Fabric":
            make_chip(chips, f"🧩 {self.count_mods(b)} модов").pack(side="left", padx=(0, 6))
        if b.get("fps_boost"):
            make_chip(chips, "⚡ FPS Boost", "#facc15").pack(side="left", padx=(0, 6))
        make_chip(chips, f"{ram / 1024:.1f} ГБ ОЗУ" + ("" if b.get("ram") else " (общая)")).pack(side="left")

        tail = ctk.CTkFrame(f, fg_color="transparent")
        tail.grid(row=2, column=1, sticky="w", pady=(6, 16))
        ctk.CTkLabel(tail, text=f"Последний запуск: {ago(b.get('last_played'))}", font=("Segoe UI", 12),
                     text_color=MUTED).pack(side="left")
        if not active:
            ctk.CTkButton(tail, text="Сделать активной", height=26, width=130, corner_radius=8,
                          fg_color="transparent", hover_color=CARD2, text_color=ACCENT,
                          font=("Segoe UI", 12, "bold"),
                          command=lambda: self.select_build(b["id"])).pack(side="left", padx=12)

        act = ctk.CTkFrame(f, fg_color="transparent")
        act.grid(row=0, column=2, rowspan=3, padx=(8, 18))
        ctk.CTkButton(act, text="▶  Играть", width=168, height=42, corner_radius=12, fg_color=ACCENT,
                      hover_color=ACCENT_HOVER, text_color="#07130b", font=("Segoe UI", 14, "bold"),
                      command=lambda: self.play_build(b)).pack()
        icons = ctk.CTkFrame(act, fg_color="transparent")
        icons.pack(pady=(8, 0))
        for text, cmd, hover in [("⚡", lambda: self.open_fps_boost(b), CARD2),
                                 ("🧩", lambda: self.open_mods_for(b), CARD2),
                                 ("🔧", lambda: self.repair_build(b), CARD2),
                                 ("✏", lambda: self.edit_build(b), CARD2),
                                 ("📁", lambda: self.open_build_folder(b), CARD2),
                                 ("🗑", lambda: self.delete_build(b), "#4a1f24")]:
            ctk.CTkButton(icons, text=text, width=26, height=32, corner_radius=9, fg_color=PANEL,
                          hover_color=hover, border_width=1, border_color=BORDER, font=("Segoe UI", 13),
                          command=cmd).pack(side="left", padx=1)

        # клик по карточке открывает меню сборки, при наведении рамка подсвечивается
        def enter(_e):
            f.configure(border_color=hover_border)

        def leave(e):
            try:
                w = self.winfo_containing(e.x_root, e.y_root)
            except Exception:
                w = None
            while w is not None:
                if w is f:
                    return
                w = getattr(w, "master", None)
            f.configure(border_color=base_border)

        f.bind("<Enter>", enter, add="+")
        f.bind("<Leave>", leave, add="+")
        self.bind_click_tree(f, lambda: self.open_build_menu(b))
        self._card_frames[b["id"]] = f
        return f

    def new_build_celebrate(self, b, text):
        """Красивое появление новой сборки: заставка с падающим блоком, затем подсветка карточки."""
        if self.cfg.get("reveal", True) and not self._reveal_active:
            self._reveal_active = True

            def done():
                self._reveal_active = False
                self.toast(text, sound=False)
                self.animate_fresh_card(b["id"])
            try:
                BuildReveal(self, b, done)
                return
            except Exception:
                traceback.print_exc()
                self._reveal_active = False
        self.toast(text)
        self.animate_fresh_card(b["id"])

    def animate_fresh_card(self, bid):
        """Карточка новой сборки выезжает справа и мерцает цветом сборки."""
        f = self._card_frames.get(bid)
        b = self.get_build(bid)
        if f is None or b is None or self.current_page != "builds":
            return
        col = from_hex(b.get("color") or ACCENT)
        t0 = time.perf_counter()

        def tick():
            p = (time.perf_counter() - t0) / 2.8
            try:
                if p >= 1 or not f.winfo_exists():
                    if f.winfo_exists():
                        active = bid == self.cfg.get("selected_build")
                        f.pack_configure(padx=(0, 6))
                        f.configure(border_width=2 if active else 1, border_color=ACCENT if active else BORDER)
                    return
                off = int(240 * (1 - ease_out_back(clamp(p / 0.3))))
                f.pack_configure(padx=(max(0, off), 6))
                glow = 0.5 + 0.5 * math.sin(p * 16) * (1 - p)
                f.configure(border_width=3, border_color=to_hex(mix(from_hex(BORDER), col, 0.4 + 0.6 * glow)))
            except Exception:
                return
            self.after(30, tick)
        tick()

    def bind_click_tree(self, widget, handler):
        """Клик по любому месту карточки (кроме кнопок) вызывает handler."""
        if isinstance(widget, (ctk.CTkButton, ctk.CTkSwitch, ctk.CTkCheckBox, ctk.CTkOptionMenu)):
            return
        try:
            widget.bind("<Button-1>", lambda _e: handler(), add="+")
        except Exception:
            pass
        for child in widget.winfo_children():
            self.bind_click_tree(child, handler)

    def open_build_menu(self, b):
        old = getattr(self, "_build_menu", None)
        if old is not None:
            try:
                old.destroy()
            except Exception:
                pass
        self._build_menu = BuildMenuDialog(self, b)

    def open_build_menu_current(self):
        b = self.current_build()
        if b:
            self.open_build_menu(b)

    def open_mods_for(self, b):
        """Открывает каталог модов для этой сборки."""
        self.select_build(b["id"])
        self.show_page("mods")
        if self.mods_tab_name != "Каталог":
            self.mod_tabs.set("Каталог")
            self.mods_tab("Каталог")

    def manage_mods(self, b):
        """Открывает список установленных модов этой сборки."""
        self.select_build(b["id"])
        self.show_page("mods")
        self.mod_tabs.set("Установленные")
        self.mods_tab("Установленные")

    # ───── FPS Boost ─────
    def open_fps_boost_current(self):
        b = self.current_build()
        if b:
            self.open_fps_boost(b)
        else:
            self.toast("Сначала создайте сборку", "warn")

    def open_fps_boost(self, b):
        have = set()
        if self.game_dir:
            md = self.build_mods_dir(b)
            if md.exists():
                have = {str(v.get("title", "")).lower() for v in load_registry(md)["mods"].values()}
        FpsBoostDialog(self, b, have,
                       lambda picks, jvm, gfx: self.start_fps_boost(b, picks, jvm, gfx),
                       lambda: self.fps_off(b))

    def start_fps_boost(self, b, picks, jvm, gfx):
        if self.busy:
            self.toast("Подождите: лаунчер сейчас занят загрузкой или ремонтом", "warn")
            return
        if self.game_dir is None:
            self.ask_game_dir(lambda: self.start_fps_boost(b, picks, jvm, gfx), "Продолжить")
            return
        if picks and b["loader"] != "Fabric":
            b["loader"] = "Fabric"
            self.persist()
            self.sync_build_state()
            self.toast("Сборка переключена на Fabric — без него моды не работают")
        steps = list(picks)
        if jvm:
            steps.append(("jvm", "Запуск Java"))
        if gfx:
            steps.append(("gfx", "Настройки графики"))
        dlg = RepairDialog(self, b, steps, "⚡  FPS Boost", "FPS Boost")
        self.busy = True
        self.play_btn.configure(state="disabled", text="FPS BOOST…")
        threading.Thread(target=self._fps_worker, args=(b, dlg, list(picks), jvm, gfx), daemon=True).start()

    def _fps_worker(self, b, dlg, picks, jvm, gfx):
        version = b["version"]
        total = max(len(picks) + (1 if jvm else 0) + (1 if gfx else 0), 1)
        n = {"done": 0}
        out = {"installed": [], "present": [], "skipped": [], "errors": [], "backup": None}

        def step(key, state, detail=""):
            self.ui(lambda: dlg.set_step(key, state, detail))

        def bump(frac=0.0):
            dlg.p_progress = (n["done"] + frac) / total
        try:
            if picks:
                md = self.build_mods_dir(b)
                md.mkdir(parents=True, exist_ok=True)
                reg = load_registry(md)
                for slug, name in picks:
                    step(slug, "run", "ищу на Modrinth…")
                    bump()

                    def status(label, d, t, name=name):
                        dlg.p_status = f"{name}: " + (f"{d * 100 // t}%" if t else "…")
                        bump(d / t if t else 0.0)
                    try:
                        proj = Modrinth.project(slug)
                        pid, title = proj["id"], proj.get("title") or name
                        if _is_installed(reg, md, pid):
                            info = reg["mods"][pid]
                            f = md / info["file"]
                            off = f.with_name(f.name + ".disabled")
                            if not f.exists() and off.exists() and info.get("boost"):
                                off.rename(f)
                                step(slug, "ok", "включён снова")
                                out["installed"].append(title)
                            else:
                                step(slug, "ok", "уже установлен")
                                out["present"].append(title)
                        else:
                            got = []
                            install_project(pid, title, version, md, reg, got, status)
                            reg["mods"][pid]["boost"] = True
                            save_registry(md, reg)
                            deps = [t for t, auto in got if auto]
                            step(slug, "ok", "установлен" + (f"  (+ {', '.join(deps)})" if deps else ""))
                            out["installed"].append(title)
                    except NoVersionError:
                        step(slug, "warn", f"нет версии под Minecraft {version}")
                        out["skipped"].append(name)
                    except Exception as exc:
                        msg = describe_error(exc)
                        step(slug, "err", msg)
                        out["errors"].append(f"{name}: {msg}")
                    n["done"] += 1
                    bump()
            if jvm:
                step("jvm", "ok", "оптимизированные флаги будут применяться при каждом запуске сборки")
                n["done"] += 1
                bump()
            if gfx:
                step("gfx", "run")
                try:
                    out["backup"] = apply_fps_options(self.build_dir(b) / "options.txt")
                    step("gfx", "ok", "дальность 8 чанков, быстрая графика, минимум частиц, без VSync")
                except Exception as exc:
                    step("gfx", "err", describe_error(exc))
                    out["errors"].append("настройки графики: " + describe_error(exc))
                n["done"] += 1
                bump()
        except Exception as exc:
            out["errors"].append(describe_error(exc))
        finally:
            self.busy = False

        lines = []
        if out["installed"]:
            lines.append("✓ Установлено: " + ", ".join(out["installed"]))
        if out["present"]:
            lines.append("• Уже были: " + ", ".join(out["present"]))
        if out["skipped"]:
            lines.append(f"⚠ Нет версии под Minecraft {version}: " + ", ".join(out["skipped"]))
        lines += [f"✗ {x}" for x in out["errors"]]
        enabled = bool(out["installed"] or out["present"] or jvm or gfx)
        ok = enabled and not out["errors"]
        summary = ("⚡ FPS Boost включён!" if enabled else "FPS Boost не включён.") + "\n" + "\n".join(lines)
        name = b["name"]

        def done():
            if enabled:
                b["fps_boost"] = True
                b["fps_jvm"] = bool(jvm)
                b["fps_gfx"] = bool(gfx)
                if out["backup"] is not None and not b.get("fps_backup"):
                    b["fps_backup"] = out["backup"]
            self.persist()
            self.play_btn.configure(state="normal", text="ИГРАТЬ")
            dlg.finish(summary.strip(), ok)
            self.refresh_play_card()
            self.builds_render()
            if ok:
                self.toast(f"⚡ FPS Boost включён в сборке «{name}»")
                self.sound.play("success")
            else:
                self.toast("FPS Boost: есть замечания — подробности в окне", "warn")
        self.ui(done)

    def fps_off(self, b):
        if not messagebox.askyesno(APP_NAME, f"Выключить FPS Boost в сборке «{b['name']}»?\n\n"
                                   "Моды буста будут отключены (не удалены), настройки графики вернутся "
                                   "к прежним.", parent=self):
            return
        n = 0
        if self.game_dir and b["loader"] == "Fabric":
            md = self.build_mods_dir(b)
            if md.exists():
                for info in load_registry(md)["mods"].values():
                    f = md / info.get("file", "")
                    if info.get("boost") and f.is_file():
                        try:
                            f.rename(f.with_name(f.name + ".disabled"))
                            n += 1
                        except OSError:
                            pass
        if self.game_dir and b.get("fps_backup"):
            try:
                restore_fps_options(self.build_dir(b) / "options.txt", b["fps_backup"])
            except Exception:
                pass
        b["fps_boost"] = False
        b["fps_backup"] = None
        self.persist()
        self.refresh_play_card()
        self.builds_render()
        self.toast(f"FPS Boost выключен (отключено модов: {n})", sound=False)

    # ───── ремонт сборки ─────
    def _java_ok(self, java):
        try:
            flags = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0
            r = subprocess.run([java, "-version"], capture_output=True, timeout=25, creationflags=flags)
            return r.returncode == 0
        except Exception:
            return False

    def repair_build(self, b):
        if self.busy:
            self.toast("Подождите: лаунчер сейчас занят загрузкой или ремонтом", "warn")
            return
        if self.game_dir is None:
            self.ask_game_dir(lambda: self.repair_build(b), "Продолжить")
            return
        steps = [("dir", "Папка сборки"), ("game", "Файлы игры"), ("java", "Java")]
        if b["loader"] == "Fabric":
            steps += [("fabric", "Загрузчик Fabric"), ("mods", "Моды")]
        dlg = RepairDialog(self, b, steps)
        self.busy = True
        self.play_btn.configure(state="disabled", text="РЕМОНТ…")
        threading.Thread(target=self._repair_worker, args=(b, dlg), daemon=True).start()

    def _repair_worker(self, b, dlg):
        mc = str(self.game_dir)
        version, loader = b["version"], b["loader"]
        st = {"max": 1}
        problems, notes = [], []

        def step(key, state, detail=""):
            self.ui(lambda: dlg.set_step(key, state, detail))

        cb = {"setStatus": lambda t: setattr(dlg, "p_status", tr_status(str(t))),
              "setMax": lambda m: st.update(max=max(int(m), 1)),
              "setProgress": lambda p: setattr(dlg, "p_progress", p / st["max"])}
        java = None
        try:
            step("dir", "run")
            inst = self.build_dir(b)
            inst.mkdir(parents=True, exist_ok=True)
            if loader == "Fabric":
                (inst / "mods").mkdir(exist_ok=True)
            step("dir", "ok", str(inst))

            step("game", "run", "проверяю клиент, библиотеки и ресурсы — недостающее докачаю…")
            dlg.p_progress = 0.0
            try:
                mll.install.install_minecraft_version(version, mc, callback=cb)
                step("game", "ok", f"Minecraft {version}: файлы на месте")
            except Exception as exc:
                step("game", "err", describe_error(exc))
                problems.append("файлы игры")

            step("java", "run", "проверяю…")
            dlg.p_progress = 0.0
            try:
                java = self.resolve_java(version, cb)
                if self._java_ok(java):
                    step("java", "ok", "Java запускается")
                else:
                    if self.cfg["java_path"]:
                        raise RuntimeError("Указанная в настройках Java не запускается — очистите путь "
                                           "в «Настройки → Java»")
                    info = mll.runtime.get_version_runtime_information(version, mc)
                    if info:
                        shutil.rmtree(Path(mc) / "runtime" / info["name"], ignore_errors=True)
                    step("java", "run", "Java повреждена — ставлю заново…")
                    java = self.resolve_java(version, cb)
                    if not self._java_ok(java):
                        raise RuntimeError("Java не запускается даже после переустановки")
                    step("java", "ok", "переустановлена")
                    notes.append("✓ Java переустановлена")
            except Exception as exc:
                java = None
                step("java", "err", describe_error(exc))
                problems.append("Java")

            if loader == "Fabric":
                step("fabric", "run", "переустанавливаю загрузчик…")
                dlg.p_progress = 0.0
                try:
                    if not mll.fabric.is_minecraft_version_supported(version):
                        raise RuntimeError(f"Fabric не поддерживает Minecraft {version}")
                    for d in (Path(mc) / "versions").glob(f"fabric-loader-*-{version}"):
                        shutil.rmtree(d, ignore_errors=True)
                    try:
                        mll.fabric.install_fabric(version, mc, callback=cb, java=java)
                    except TypeError:
                        mll.fabric.install_fabric(version, mc, callback=cb)
                    step("fabric", "ok", "Fabric переустановлен")
                except Exception as exc:
                    step("fabric", "err", describe_error(exc))
                    problems.append("Fabric")

                step("mods", "run", "проверяю файлы и совместимость…")
                dlg.p_progress = None
                try:
                    res = repair_mods(self.build_mods_dir(b), version,
                                      lambda label, d, t: setattr(dlg, "p_status", label))
                    notes += [f"✓ {x}" for x in res["fixed"]]
                    notes += [f"⚠ Отключён (несовместим с {version}, замены нет): {x}" for x in res["disabled"]]
                    notes += [f"⚠ Повреждённый файл убран из загрузки: {x}" for x in res["broken"]]
                    notes += [f"✗ {x}" for x in res["errors"]]
                    bad = res["disabled"] or res["broken"] or res["errors"]
                    detail = f"проверено файлов: {res['checked']}"
                    if res["fixed"]:
                        detail += f", исправлено: {len(res['fixed'])}"
                    if res["disabled"]:
                        detail += f", отключено: {len(res['disabled'])}"
                    step("mods", "warn" if bad else "ok", detail)
                except Exception as exc:
                    step("mods", "err", describe_error(exc))
                    problems.append("моды")
        except Exception as exc:
            problems.append(describe_error(exc))
        finally:
            self.busy = False
        ok = not problems
        lines = notes[:10]
        if len(notes) > 10:
            lines.append(f"…и ещё {len(notes) - 10}")
        if ok:
            summary = "Готово! Сборка проверена." + ("\n" + "\n".join(lines) if lines else " Проблем не найдено.")
        else:
            summary = ("Не удалось исправить: " + ", ".join(problems)
                       + ". Проверьте интернет и попробуйте ещё раз.\n" + "\n".join(lines)).strip()
        name = b["name"]

        def done():
            self.play_btn.configure(state="normal", text="ИГРАТЬ")
            dlg.finish(summary, ok)
            self.refresh_play_card()
            self.builds_render()
            if ok:
                self.toast(f"Сборка «{name}» проверена и починена")
                self.sound.play("success")
            else:
                self.toast(f"Ремонт «{name}» завершён с замечаниями", "warn")
        self.ui(done)

    def play_build(self, b):
        self.select_build(b["id"])
        self.show_page("play")
        self.on_play()

    def new_build(self, allowed=None, force_fabric=False, on_created=None, on_cancel=None):
        if not self.all_versions:
            self.toast("Список версий ещё не загружен — подождите пару секунд", "warn")
            if on_cancel:
                on_cancel()
            return

        def saved(b, _is_new):
            self.cfg["builds"].append(b)
            self.persist()
            self.builds_render()
            if on_created:
                on_created(b)
            else:
                self.select_build(b["id"])
                self.new_build_celebrate(b, f"Сборка «{b['name']}» создана и выбрана")
        BuildDialog(self, None, saved, on_cancel, allowed, force_fabric)

    def edit_build(self, b):
        def saved(build, _is_new):
            self.persist()
            if build["id"] == self.cfg.get("selected_build"):
                self.sync_build_state()
                if self.current_page == "mods":
                    self.on_mods_shown()
            self.builds_render()
            self.toast(f"Сборка «{build['name']}» сохранена", sound=False)
        BuildDialog(self, b, saved)

    def duplicate_build(self, b):
        if not self.game_dir:
            self.toast("Папка игры ещё не выбрана — запустите любую сборку", "warn")
            return
        nb = make_build(f"{b['name']} (копия)", b["version"], b["loader"], b.get("color"), b.get("ram", 0))
        src, dst = self.build_dir(b), self.build_dir(nb)
        self.toast("Копирую моды и настройки…", sound=False)

        def work():
            try:
                if src.exists():
                    copy_build_data(src, dst)
                else:
                    dst.mkdir(parents=True, exist_ok=True)
            except Exception as exc:
                msg = describe_error(exc)
                self.ui(lambda m=msg: self.toast(f"Не удалось скопировать: {m}", "err"))
                return

            def done():
                self.cfg["builds"].append(nb)
                self.persist()
                self.builds_render()
                self.new_build_celebrate(nb, f"Создана «{nb['name']}»: моды и настройки скопированы, миры — нет")
            self.ui(done)
        threading.Thread(target=work, daemon=True).start()

    def delete_build(self, b):
        folder = deletable_folder(self.game_dir, b)
        text = f"Удалить сборку «{b['name']}»?"
        wipe = False
        if folder is not None and folder.exists():
            text += ("\n\nДа — удалить вместе с файлами (миры, моды, настройки)\n"
                     "Нет — только убрать из списка, файлы останутся на диске\n"
                     "Отмена — ничего не делать")
            ans = messagebox.askyesnocancel(APP_NAME, text, parent=self)
            if ans is None:
                return
            wipe = bool(ans)
        elif not messagebox.askyesno(APP_NAME, text, parent=self):
            return
        self.cfg["builds"] = [x for x in self.cfg["builds"] if x["id"] != b["id"]]
        if self.cfg.get("selected_build") == b["id"]:
            rest = self.cfg["builds"]
            self.cfg["selected_build"] = rest[0]["id"] if rest else ""
        if wipe:
            threading.Thread(target=lambda: shutil.rmtree(folder, ignore_errors=True), daemon=True).start()
        self.persist()
        self.sync_build_state()
        self.builds_render()
        self.toast(f"Сборка «{b['name']}» удалена", sound=False)

    def open_build_folder(self, b):
        if not self.game_dir:
            self.toast("Папка игры ещё не выбрана — запустите любую сборку", "warn")
            return
        try:
            d = self.build_dir(b)
            d.mkdir(parents=True, exist_ok=True)
            open_path(d)
        except Exception as exc:
            self.toast(f"Не удалось открыть папку: {exc}", "err")

    def open_build_picker(self):
        """Быстрый выбор активной сборки."""
        win = ctk.CTkToplevel(self)
        win.title("Выбор сборки")
        win.geometry("420x560")
        win.configure(fg_color=BG)
        win.transient(self)
        apply_icon(win)
        win.after(200, lambda: (win.grab_set(), win.focus_force()))
        win.bind("<Escape>", lambda _e: win.destroy())
        ctk.CTkLabel(win, text="Выберите сборку", font=("Segoe UI", 20, "bold"), text_color=TEXT).pack(
            anchor="w", padx=20, pady=(18, 8))

        foot = ctk.CTkFrame(win, fg_color="transparent")
        foot.pack(side="bottom", fill="x", padx=16, pady=(0, 16))
        ctk.CTkButton(foot, text="＋  Новая сборка", height=42, corner_radius=12, fg_color=ACCENT,
                      hover_color=ACCENT_HOVER, text_color="#07130b", font=("Segoe UI", 13, "bold"),
                      command=lambda: (win.destroy(), self.new_build())).pack(fill="x")
        ctk.CTkButton(foot, text="📦  Управление сборками", height=38, corner_radius=12, fg_color=PANEL,
                      hover_color=CARD2, border_width=1, border_color=BORDER, font=("Segoe UI", 13),
                      command=lambda: (win.destroy(), self.show_page("builds"))).pack(fill="x", pady=(8, 0))

        lst = ctk.CTkScrollableFrame(win, fg_color=CARD, corner_radius=16, border_width=1, border_color=BORDER)
        lst.pack(fill="both", expand=True, padx=16, pady=(0, 12))
        sel = self.cfg.get("selected_build")
        if not self.cfg["builds"]:
            ctk.CTkLabel(lst, text="Сборок пока нет", text_color=MUTED).pack(pady=30)

        def choose(bid):
            self.select_build(bid)
            win.destroy()
        for b in self.ordered_builds():
            row = ctk.CTkFrame(lst, fg_color=CARD2 if b["id"] == sel else "transparent", corner_radius=12)
            row.pack(fill="x", pady=2, padx=2)
            cv = Canvas(row, width=44, height=44, bg=CARD2 if b["id"] == sel else CARD,
                        highlightthickness=0, bd=0)
            cv.pack(side="left", padx=(8, 0), pady=6)
            draw_cube(cv, 22, 20, 15, "x", b.get("color"))
            ctk.CTkButton(row, text=f"{b['name']}\nMinecraft {b['version']}  ·  {b['loader']}", anchor="w",
                          height=54, corner_radius=10, fg_color="transparent", hover_color=CARD2,
                          text_color=TEXT, font=("Segoe UI", 13),
                          command=lambda bid=b["id"]: choose(bid)).pack(side="left", fill="x", expand=True)

    def build_account_page(self):
        page = ctk.CTkFrame(self.content, fg_color="transparent")
        self.header(page, "Аккаунт", "Профиль игрока и способ входа")

        c = self.card(page)
        row = ctk.CTkFrame(c, fg_color="transparent")
        row.pack(fill="x", padx=22, pady=22)
        self.acc_avatar = ctk.CTkLabel(row, text="", width=96, height=96)
        self.acc_avatar.pack(side="left")
        box = ctk.CTkFrame(row, fg_color="transparent")
        box.pack(side="left", padx=20)
        self.acc_name = ctk.CTkLabel(box, text="", font=("Segoe UI", 24, "bold"), text_color=TEXT)
        self.acc_name.pack(anchor="w")
        self.acc_badge = ctk.CTkLabel(box, text="", font=("Segoe UI", 12, "bold"), corner_radius=8,
                                      fg_color=PANEL, text_color=ACCENT, width=110, height=26)
        self.acc_badge.pack(anchor="w", pady=(6, 0))

        self.acc_hint = ctk.CTkLabel(c, text="", text_color=MUTED, justify="left", wraplength=640,
                                     anchor="w", font=("Segoe UI", 12))
        self.acc_hint.pack(anchor="w", padx=22)
        btns = ctk.CTkFrame(c, fg_color="transparent")
        btns.pack(anchor="w", padx=22, pady=20)
        ctk.CTkButton(btns, text="Войти через Microsoft", height=42, corner_radius=12,
                      fg_color=ACCENT, hover_color=ACCENT_HOVER, text_color="#07130b",
                      font=("Segoe UI", 13, "bold"), command=self.microsoft_login).pack(side="left", padx=(0, 10))
        ctk.CTkButton(btns, text="Выйти", height=42, corner_radius=12, fg_color=PANEL, hover_color=CARD2,
                      border_width=1, border_color=BORDER, command=self.logout).pack(side="left")
        return page

    # ───── страница «Настройки» ─────
    def build_settings_page(self):
        page = ctk.CTkScrollableFrame(self.content, fg_color="transparent")
        self.header(page, "Настройки", "Память, Java, внешний вид")

        # память
        steps = max(1, (self.max_ram - 1024) // 512)
        mem = self.card(page, "Оперативная память",
                        f"У вас {self.total_ram / 1024:.1f} ГБ ОЗУ. Максимум {self.max_ram / 1024:.1f} ГБ — "
                        f"остальное оставляем системе. Рекомендуем {self.rec_ram / 1024:.1f} ГБ.")
        self.ram_label = ctk.CTkLabel(mem, text="", font=("Segoe UI", 22, "bold"), text_color=ACCENT)
        self.ram_label.pack(anchor="w", padx=22)
        self.ram_slider = ctk.CTkSlider(mem, from_=1024, to=self.max_ram, number_of_steps=steps,
                                        progress_color=ACCENT, button_color=ACCENT,
                                        button_hover_color=ACCENT_HOVER, command=self.on_ram_change)
        self.ram_slider.set(self.cfg["ram"])
        self.ram_slider.pack(fill="x", padx=22, pady=(8, 10))
        presets = ctk.CTkFrame(mem, fg_color="transparent")
        presets.pack(anchor="w", padx=22, pady=(0, 18))
        for mb in [2048, 3072, 4096, 6144, 8192]:
            if mb <= self.max_ram:
                ctk.CTkButton(presets, text=f"{mb // 1024} ГБ", width=64, height=32, corner_radius=10,
                              fg_color=PANEL, hover_color=CARD2, border_width=1, border_color=BORDER,
                              command=lambda m=mb: self.set_ram(m)).pack(side="left", padx=(0, 8))
        ctk.CTkButton(presets, text="★ Рекомендуемое", height=32, corner_radius=10, fg_color=ACCENT,
                      hover_color=ACCENT_HOVER, text_color="#07130b",
                      command=lambda: self.set_ram(self.rec_ram)).pack(side="left")
        self.on_ram_change(self.cfg["ram"])

        # java
        java = self.card(page, "Java", "По умолчанию лаунчер сам скачивает нужную Java от Mojang. "
                                       "Указывайте свой путь только если это действительно нужно.")
        self.java_entry = ctk.CTkEntry(java, placeholder_text="Путь к java.exe (пусто = авто)", height=40,
                                       corner_radius=12, fg_color=PANEL, border_color=BORDER)
        self.java_entry.insert(0, self.cfg["java_path"])
        self.java_entry.pack(fill="x", padx=22, pady=(0, 8))
        self.jvm_entry = ctk.CTkEntry(java, placeholder_text="Доп. JVM-аргументы", height=40,
                                      corner_radius=12, fg_color=PANEL, border_color=BORDER)
        self.jvm_entry.insert(0, self.cfg["jvm_args"])
        self.jvm_entry.pack(fill="x", padx=22, pady=(0, 20))

        # параметры
        opt = self.card(page, "Параметры")
        self.snap_switch = ctk.CTkSwitch(opt, text="Показывать снапшоты", progress_color=ACCENT,
                                         command=self.apply_version_filter)
        self.close_switch = ctk.CTkSwitch(opt, text="Закрывать лаунчер при запуске игры", progress_color=ACCENT)
        self.full_switch = ctk.CTkSwitch(opt, text="Полноэкранный режим", progress_color=ACCENT)
        self.askmod_switch = ctk.CTkSwitch(opt, text="Спрашивать, в какую сборку ставить мод",
                                           progress_color=ACCENT)
        for sw, key in [(self.snap_switch, "show_snapshots"), (self.close_switch, "close_on_launch"),
                        (self.full_switch, "fullscreen"), (self.askmod_switch, "ask_mod_version")]:
            if self.cfg[key]:
                sw.select()
            sw.pack(anchor="w", padx=22, pady=7)
        ctk.CTkFrame(opt, height=10, fg_color="transparent").pack()

        # папка игры
        fol = self.card(page, "Папка установки", "Здесь хранятся версии игры, миры, моды и Java.")
        self.dir_label = ctk.CTkLabel(fol, text="", font=("Consolas", 12), text_color=TEXT, anchor="w",
                                      justify="left", wraplength=640)
        self.dir_label.pack(anchor="w", padx=22, pady=(0, 10))
        frow = ctk.CTkFrame(fol, fg_color="transparent")
        frow.pack(anchor="w", padx=22, pady=(0, 10))
        ctk.CTkButton(frow, text="Изменить…", height=38, corner_radius=12, fg_color=ACCENT,
                      hover_color=ACCENT_HOVER, text_color="#07130b",
                      command=lambda: self.ask_game_dir(
                          lambda: (self.save_config(), self.toast("Папка игры сохранена")),
                          "Сохранить")).pack(side="left", padx=(0, 10))
        ctk.CTkButton(frow, text="📁  Открыть", height=38, corner_radius=12, fg_color=PANEL,
                      hover_color=CARD2, border_width=1, border_color=BORDER,
                      command=self.open_game_dir).pack(side="left")
        self.ask_switch = ctk.CTkSwitch(fol, text="Спрашивать папку при каждом запуске игры",
                                        progress_color=ACCENT)
        self.ask_switch.pack(anchor="w", padx=22, pady=(0, 20))
        self.sync_dir_ui()

        # звук и эффекты
        fx = self.card(page, "Звук и эффекты", "Звуки создаются самим лаунчером — ничего скачивать не нужно.")
        self.sound_switch = ctk.CTkSwitch(fx, text="Звуки интерфейса", progress_color=ACCENT,
                                          command=self.on_sound_toggle)
        self.intro_switch = ctk.CTkSwitch(fx, text="Заставка при запуске лаунчера", progress_color=ACCENT)
        self.snow_switch = ctk.CTkSwitch(fx, text="Снегопад на баннере ❄", progress_color=ACCENT,
                                         command=self.on_snow_toggle)
        self.reveal_switch = ctk.CTkSwitch(fx, text="Анимация создания сборки", progress_color=ACCENT)
        for sw, key in [(self.sound_switch, "sound"), (self.intro_switch, "intro"),
                        (self.reveal_switch, "reveal"), (self.snow_switch, "snow")]:
            if self.cfg[key]:
                sw.select()
            sw.pack(anchor="w", padx=22, pady=7)
        ctk.CTkLabel(fx, text="Громкость звуков", text_color=MUTED, font=("Segoe UI", 12)).pack(
            anchor="w", padx=22, pady=(10, 0))
        self.vol_slider = ctk.CTkSlider(fx, from_=0, to=100, number_of_steps=20, progress_color=ACCENT,
                                        button_color=ACCENT, button_hover_color=ACCENT_HOVER,
                                        command=self.on_volume_change)
        self.vol_slider.set(self.cfg["sound_volume"])
        self.vol_slider.pack(fill="x", padx=22, pady=(6, 20))

        # тема
        th = self.card(page, "Цветовая тема", "Применяется после перезапуска лаунчера.")
        row = ctk.CTkFrame(th, fg_color="transparent")
        row.pack(anchor="w", padx=22, pady=(0, 20))
        self.theme_btns = {}
        for name, (acc, hov, _a, _b) in THEMES.items():
            b = ctk.CTkButton(row, text="", width=40, height=40, corner_radius=20, fg_color=acc,
                              hover_color=hov, border_width=3 if name == self.cfg["theme"] else 0,
                              border_color=TEXT, command=lambda n=name: self.choose_theme(n))
            b.pack(side="left", padx=(0, 10))
            self.theme_btns[name] = b
        return page

    def choose_theme(self, name):
        self.cfg["theme"] = name
        for n, b in self.theme_btns.items():
            b.configure(border_width=3 if n == name else 0)
        self.toast(f"Тема «{name}» выбрана — перезапустите лаунчер")

    def set_ram(self, mb):
        self.ram_slider.set(mb)
        self.on_ram_change(mb)

    def on_ram_change(self, value):
        mb = int(round(float(value) / 512) * 512)
        mb = max(1024, min(mb, self.max_ram))
        self.cfg["ram"] = mb
        warn = mb > self.total_ram * 0.7
        self.ram_label.configure(
            text=f"{mb / 1024:.1f} ГБ" + ("   ⚠ может тормозить систему" if warn else ""),
            text_color=WARN if warn else ACCENT)
        self.update_subtitle()

    # ───── страница «О лаунчере» ─────
    # ───── страница «Моды» ─────
    def mods_dir(self):
        b = self.current_build()
        if not self.game_dir or not b:
            return None
        return self.build_mods_dir(b)

    def build_mods_page(self):
        page = ctk.CTkFrame(self.content, fg_color="transparent")
        page.grid_columnconfigure(0, weight=1)
        page.grid_rowconfigure(3, weight=1)

        head = ctk.CTkFrame(page, fg_color="transparent")
        head.grid(row=0, column=0, sticky="ew")
        ctk.CTkLabel(head, text="Моды", font=("Segoe UI", 26, "bold"), text_color=TEXT).pack(anchor="w")
        self.mods_ctx = ctk.CTkLabel(head, text="", font=("Segoe UI", 13), text_color=MUTED)
        self.mods_ctx.pack(anchor="w", pady=(0, 4))
        ctk.CTkButton(head, text="▶  Играть с модами", height=40, corner_radius=12, fg_color=ACCENT,
                      hover_color=ACCENT_HOVER, text_color="#07130b", font=("Segoe UI", 13, "bold"),
                      command=self.play_with_mods).place(relx=1.0, rely=0.0, anchor="ne", y=4)
        ctk.CTkButton(head, text="⚡  FPS Boost", height=40, corner_radius=12, fg_color=PANEL,
                      hover_color=CARD2, border_width=2, border_color=ACCENT, text_color=ACCENT,
                      font=("Segoe UI", 13, "bold"),
                      command=self.open_fps_boost_current).place(relx=1.0, rely=0.0, anchor="ne", x=-190, y=4)

        bar = ctk.CTkFrame(page, fg_color=CARD, corner_radius=18, border_width=1, border_color=BORDER)
        bar.grid(row=1, column=0, sticky="ew", pady=(6, 10))
        bar.grid_columnconfigure(0, weight=1)
        self.mod_search = ctk.CTkEntry(bar, placeholder_text="Поиск модов: Sodium, Iris, Mod Menu…", height=42,
                                       corner_radius=12, fg_color=PANEL, border_color=BORDER,
                                       font=("Segoe UI", 13))
        self.mod_search.grid(row=0, column=0, sticky="ew", padx=(16, 8), pady=(14, 8))
        self.mod_search.bind("<Return>", lambda _e: self.mods_search())
        self.mod_search.bind("<KeyRelease>", self._on_search_key)
        ctk.CTkButton(bar, text="🔍  Найти", width=110, height=42, corner_radius=12, fg_color=ACCENT,
                      hover_color=ACCENT_HOVER, text_color="#07130b", font=("Segoe UI", 13, "bold"),
                      command=self.mods_search).grid(row=0, column=1, padx=(0, 16), pady=(14, 8))
        flt = ctk.CTkFrame(bar, fg_color="transparent")
        flt.grid(row=1, column=0, columnspan=2, sticky="w", padx=16, pady=(0, 14))
        self.mods_ver_btn = ctk.CTkButton(flt, text="Сборка …  ▾", width=270, height=40, anchor="w",
                                          corner_radius=12, fg_color=PANEL, hover_color=CARD2,
                                          border_width=1, border_color=BORDER, text_color=TEXT,
                                          font=("Segoe UI", 13), command=self.open_build_picker)
        self.mods_ver_btn.pack(side="left", padx=(0, 8))
        self.mod_cat = ctk.CTkOptionMenu(flt, values=list(MOD_CATEGORIES), width=170, height=40,
                                         corner_radius=12, fg_color=PANEL, button_color=PANEL,
                                         button_hover_color=CARD2, dropdown_fg_color=CARD,
                                         command=lambda _v: self.mods_search())
        self.mod_cat.pack(side="left", padx=(0, 8))
        self.mod_sort = ctk.CTkOptionMenu(flt, values=list(MOD_SORTS), width=190, height=40,
                                          corner_radius=12, fg_color=PANEL, button_color=PANEL,
                                          button_hover_color=CARD2, dropdown_fg_color=CARD,
                                          command=lambda _v: self.mods_search())
        self.mod_sort.pack(side="left")

        self.mod_tabs = ctk.CTkSegmentedButton(
            page, values=["Каталог", "Установленные"], command=self.mods_tab, height=36,
            selected_color=ACCENT, selected_hover_color=ACCENT_HOVER, unselected_color=CARD,
            unselected_hover_color=CARD2, fg_color=CARD, text_color=TEXT, font=("Segoe UI", 13, "bold"))
        self.mod_tabs.set("Каталог")
        self.mod_tabs.grid(row=2, column=0, sticky="w", pady=(0, 8))
        self.mods_tab_name = "Каталог"

        body = ctk.CTkFrame(page, fg_color="transparent")
        body.grid(row=3, column=0, sticky="nsew")
        body.grid_columnconfigure(0, weight=1)
        body.grid_rowconfigure(0, weight=1)
        self.mod_list = ctk.CTkScrollableFrame(body, fg_color="transparent")
        self.inst_list = ctk.CTkScrollableFrame(body, fg_color="transparent")
        self.mod_list.grid(row=0, column=0, sticky="nsew")

        self.mods_status = ctk.CTkLabel(page, text="", font=("Segoe UI", 12), text_color=MUTED, anchor="w")
        self.mods_status.grid(row=4, column=0, sticky="ew", pady=(8, 0))
        return page

    def mods_refresh_header(self):
        b = self.current_build()
        extra = "" if self.game_dir else "  ·  папку установки выберем при первой загрузке"
        hint = ""
        if b:
            name = b["name"] if len(b["name"]) <= 16 else b["name"][:15] + "…"
            self.mods_ver_btn.configure(text=f"📦 {name}  ·  {b['version']}  ▾")
            if b["loader"] != "Fabric":
                hint = "  ·  сборка на Vanilla: при установке мода она перейдёт на Fabric"
        else:
            self.mods_ver_btn.configure(text="Сборок нет — создайте  ▾")
        self.mods_ctx.configure(text=f"Каталог Modrinth  ·  Fabric  ·  Minecraft {self.version or '…'}{hint}{extra}")

    def on_mods_shown(self):
        self.mods_refresh_header()
        if not self.cfg["builds"] and self.all_versions:
            self._mods_loaded_for = None
            if self.mods_tab_name == "Установленные":
                self.mods_render_installed()
                return
            for w in self.mod_list.winfo_children():
                w.destroy()
            self._more_btn = None
            ctk.CTkLabel(self.mod_list, justify="center", font=("Segoe UI", 15), text_color=MUTED,
                         text="Моды ставятся в сборки.\nСоздайте первую сборку — и можно выбирать моды.").pack(
                pady=(50, 14))
            ctk.CTkButton(self.mod_list, text="＋  Создать сборку", height=44, corner_radius=12,
                          fg_color=ACCENT, hover_color=ACCENT_HOVER, text_color="#07130b",
                          font=("Segoe UI", 14, "bold"), command=self.new_build).pack()
            self.mods_status.configure(text="Сборок пока нет")
            return
        if not self.version:
            self.mods_status.configure(text="Ждём список версий Minecraft…")
            self.after(1200, lambda: self.current_page == "mods" and self.on_mods_shown())
            return
        if self.mods_tab_name == "Установленные":
            self.mods_render_installed()
        elif self._mods_loaded_for != self.version:
            self.mods_search()

    def mods_tab(self, value):
        self.mods_tab_name = value
        if value == "Каталог":
            self.inst_list.grid_forget()
            self.mod_list.grid(row=0, column=0, sticky="nsew")
            if self._mods_loaded_for != self.version:
                self.mods_search()
        else:
            self.mod_list.grid_forget()
            self.inst_list.grid(row=0, column=0, sticky="nsew")
            self.mods_render_installed()

    def _on_search_key(self, e):
        if e.keysym in ("Return", "Tab", "Left", "Right", "Up", "Down", "Home", "End", "Escape") \
                or e.keysym.startswith(("Shift", "Control", "Alt")):
            return
        if self._search_job:
            self.after_cancel(self._search_job)
        self._search_job = self.after(550, self.mods_search)  # поиск идёт сам, пока вы печатаете

    def play_with_mods(self):
        b = self.current_build()
        if not b:
            self.toast("Сначала создайте сборку", "warn")
            return
        if b["loader"] != "Fabric":
            b["loader"] = "Fabric"
            self.persist()
            self.sync_build_state()
        self.show_page("play")
        self.on_play()

    # ----- поиск -----
    def mods_search(self, append=False):
        if self._search_job:
            try:
                self.after_cancel(self._search_job)
            except Exception:
                pass
            self._search_job = None
        version = self.version
        if not version:
            self.mods_status.configure(text="Ждём список версий Minecraft…")
            return
        self._mods_loaded_for = version
        if self.mods_tab_name != "Каталог":
            self.mod_tabs.set("Каталог")
            self.mods_tab("Каталог")
        offset = self.mods_offset if append else 0
        query = self.mod_search.get().strip()
        category = MOD_CATEGORIES.get(self.mod_cat.get())
        sort = MOD_SORTS.get(self.mod_sort.get(), "downloads")
        if query and sort == "downloads":
            sort = "relevance"  # при поиске по названию лучше показывать самые подходящие
        token = self._mods_token = object()
        self.mods_status.configure(text="Поиск…")

        def work():
            try:
                data = Modrinth.search(query, version, category, sort, offset)
            except Exception as exc:
                msg = describe_error(exc)
                self.ui(lambda m=msg: self.mods_error(m, token))
                return
            self.ui(lambda: self.mods_render(data, token, append, version))
        threading.Thread(target=work, daemon=True).start()

    def mods_error(self, msg, token):
        if token is not self._mods_token:
            return
        for w in self.mod_list.winfo_children():
            w.destroy()
        self._more_btn = None
        ctk.CTkLabel(self.mod_list, text="⚠  " + msg, font=("Segoe UI", 14), text_color=WARN,
                     wraplength=520, justify="center").pack(pady=(40, 12))
        ctk.CTkButton(self.mod_list, text="Повторить", height=40, corner_radius=12, fg_color=ACCENT,
                      hover_color=ACCENT_HOVER, text_color="#07130b",
                      command=self.mods_search).pack()
        self.mods_status.configure(text="Не удалось загрузить каталог")

    def mods_render(self, data, token, append, version):
        if token is not self._mods_token:
            return
        if not append:
            for w in self.mod_list.winfo_children():
                w.destroy()
            self.mod_buttons = {}
            self._more_btn = None
            self.mods_offset = 0
        elif self._more_btn is not None:
            try:
                self._more_btn.destroy()
            except Exception:
                pass
            self._more_btn = None

        hits = data.get("hits", [])
        total = int(data.get("total_hits", 0))
        md = self.mods_dir()
        installed = set()
        if md and md.exists():
            reg = load_registry(md)
            installed = {pid for pid in reg["mods"] if _is_installed(reg, md, pid)}

        if not hits and not append:
            ctk.CTkLabel(self.mod_list, justify="center", font=("Segoe UI", 14), text_color=MUTED,
                         text=f"Ничего не найдено для Minecraft {version} + Fabric.\n"
                              "Попробуйте другой запрос, категорию или версию игры.").pack(pady=40)
        for hit in hits:
            self.mod_card(hit, hit.get("project_id") in installed)
        self.mods_offset += len(hits)
        if self.mods_offset < total:
            self._more_btn = ctk.CTkButton(
                self.mod_list, text=f"Показать ещё ({total - self.mods_offset})", height=42,
                corner_radius=12, fg_color=PANEL, hover_color=CARD2, border_width=1,
                border_color=BORDER, command=lambda: self.mods_search(append=True))
            self._more_btn.pack(pady=14)
        self.mods_status.configure(text=f"Найдено модов: {total}")

    def mod_card(self, hit, installed):
        pid = hit.get("project_id")
        f = ctk.CTkFrame(self.mod_list, fg_color=CARD, corner_radius=16, border_width=1, border_color=BORDER)
        f.pack(fill="x", pady=5, padx=(0, 6))
        f.grid_columnconfigure(1, weight=1)
        icon = ctk.CTkLabel(f, text="🧩", width=60, height=60, corner_radius=14, fg_color=PANEL,
                            font=("Segoe UI", 26))
        icon.grid(row=0, column=0, rowspan=3, padx=16, pady=16)
        ctk.CTkLabel(f, text=hit.get("title") or "Без названия", font=("Segoe UI", 15, "bold"),
                     text_color=TEXT, anchor="w").grid(row=0, column=1, sticky="w", pady=(14, 0))
        author = hit.get("author") or "?"
        meta = f"{author}   ·   ⬇ {fmt_num(hit.get('downloads', 0))}   ·   ♥ {fmt_num(hit.get('follows', 0))}"
        ctk.CTkLabel(f, text=meta, font=("Segoe UI", 12), text_color=MUTED, anchor="w").grid(
            row=1, column=1, sticky="w")
        ctk.CTkLabel(f, text=(hit.get("description") or "").strip(), font=("Segoe UI", 12),
                     text_color="#aab2c2", wraplength=480, justify="left", anchor="w").grid(
            row=2, column=1, sticky="w", pady=(2, 14), padx=(0, 10))
        btn = ctk.CTkButton(f, text="Установить", width=140, height=42, corner_radius=12, fg_color=ACCENT,
                            hover_color=ACCENT_HOVER, text_color="#07130b", font=("Segoe UI", 13, "bold"))
        btn.configure(command=lambda h=hit, b=btn: self.install_mod(h, b))
        if installed:
            self.set_mod_button(btn, True)
        btn.grid(row=0, column=2, rowspan=3, padx=16)
        if pid:
            self.mod_buttons[pid] = btn
        self.load_mod_icon(hit.get("icon_url"), icon)

    def set_mod_button(self, btn, installed):
        try:
            if installed:
                btn.configure(text="✓ Установлен", state="disabled", fg_color=PANEL,
                              text_color=ACCENT, text_color_disabled=ACCENT)
            else:
                btn.configure(text="Установить", state="normal", fg_color=ACCENT,
                              text_color="#07130b")
        except Exception:
            pass

    def load_mod_icon(self, url, label):
        if not url:
            return

        def work():
            img = self._icon_cache.get(url)
            if img is None:
                try:
                    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
                    with urllib.request.urlopen(req, timeout=10) as r:
                        img = Image.open(io.BytesIO(r.read())).convert("RGBA")
                    self._icon_cache[url] = img
                except Exception:
                    return
            self.ui(lambda: self._set_icon(label, img))
        try:
            self.icon_pool.submit(work)
        except Exception:
            pass

    def _set_icon(self, label, img):
        try:
            if label.winfo_exists():
                pic = rounded_avatar(img, 120, Image.LANCZOS)
                ci = ctk.CTkImage(pic, pic, size=(60, 60))
                label.configure(image=ci, text="")
                label._ci = ci
        except Exception:
            pass

    # ----- установка -----
    def refresh_mod_button(self, pid):
        """Состояние кнопки зависит от того, стоит ли мод в сборке выбранной версии."""
        btn = self.mod_buttons.get(pid)
        if btn is None:
            return
        md = self.mods_dir()
        ok = bool(md and md.exists() and _is_installed(load_registry(md), md, pid))
        self.set_mod_button(btn, ok)

    def install_mod(self, hit, btn):
        if self.game_dir is None:
            self.ask_game_dir(lambda: self.install_mod(hit, btn), "Продолжить")
            return
        pid = hit.get("project_id")
        if not pid or pid in self._installing:
            return
        cur = self.current_build()
        if not self.cfg["builds"]:
            self.toast("Сначала создайте сборку, в которую поставить мод", "warn")
            self.new_build()
            return
        if not self.cfg.get("ask_mod_version", True) and cur:
            self.start_mod_install(hit, [cur["id"]], False)
            return
        self._installing.add(pid)
        try:
            btn.configure(state="disabled", text="Проверка версий…")
        except Exception:
            pass

        def work():
            try:
                found = Modrinth.fabric_game_versions(pid)
            except Exception as exc:
                msg = describe_error(exc)
                self.ui(lambda m=msg: self.mod_prompt_failed(pid, m))
                return
            self.ui(lambda: self.show_mod_dialog(hit, found))
        threading.Thread(target=work, daemon=True).start()

    def mod_prompt_failed(self, pid, msg):
        self._installing.discard(pid)
        self.refresh_mod_button(pid)
        self.toast(msg, "err")

    def show_mod_dialog(self, hit, found, pre=None):
        pid, title = hit["project_id"], hit.get("title") or "Мод"
        if not found:
            self.mod_prompt_failed(pid, f"У мода «{title}» нет Fabric-версий")
            return
        active = self.cfg.get("selected_build")
        entries = []
        for b in self.ordered_builds():
            ok = b["version"] in found
            md = self.build_mods_dir(b)
            has = bool(ok and md.exists() and _is_installed(load_registry(md), md, pid))
            tags = []
            if b["id"] == active:
                tags.append("активная")
            if has:
                tags.append("мод уже стоит")
            elif not ok:
                tags.append(f"нет версии под {b['version']}")
            elif b["loader"] != "Fabric":
                tags.append("перейдёт на Fabric")
            entries.append({"id": b["id"], "name": b["name"], "color": b.get("color"), "ok": ok, "has": has,
                            "sub": f"Minecraft {b['version']}  ·  {b['loader']}", "tags": tags})
        avail = [e["id"] for e in entries if e["ok"] and not e["has"]]
        if pre in avail:
            preselect = pre
        elif active in avail:
            preselect = active
        else:
            preselect = avail[0] if avail else None
        note = ""
        if not any(e["ok"] for e in entries):
            order = {v["id"]: i for i, v in enumerate(self.all_versions)}
            newest = sorted(found, key=lambda v: (order.get(v, 10 ** 6), v))[:6]
            note = ("Ни одна из ваших сборок не подходит. У мода есть Fabric-сборки для: "
                    + ", ".join(newest) + ". Создайте новую сборку под эти версии.")
        ModInstallDialog(
            self, title, entries, preselect, note,
            lambda bid: str(self.build_mods_dir(self.get_build(bid))), active,
            lambda ids, select: self.start_mod_install(hit, ids, select),
            lambda: (self._installing.discard(pid), self.refresh_mod_button(pid)),
            lambda: self.new_build(
                allowed=found, force_fabric=True,
                on_created=lambda nb: self.show_mod_dialog(hit, found, pre=nb["id"]),
                on_cancel=lambda: self.show_mod_dialog(hit, found)))

    def start_mod_install(self, hit, build_ids, select_flag):
        pid = hit["project_id"]
        self._installing.add(pid)
        converted = []
        for bid in build_ids:
            b = self.get_build(bid)
            if b and b["loader"] != "Fabric":
                b["loader"] = "Fabric"
                converted.append(b["name"])
        if converted:
            self.persist()
            self.sync_build_state()
            self.toast("Переключено на Fabric: " + ", ".join(converted))
        btn = self.mod_buttons.get(pid)
        if btn is not None:
            try:
                btn.configure(state="disabled", text="Установка…")
            except Exception:
                pass
        threading.Thread(target=self._install_worker, args=(hit, list(build_ids), select_flag),
                         daemon=True).start()

    def _install_worker(self, hit, build_ids, select_flag):
        pid, title = hit["project_id"], hit.get("title") or hit["project_id"]
        done, done_ids, errors, deps_all = [], [], [], []
        try:
            for bid in build_ids:
                b = self.get_build(bid)
                if not b:
                    continue
                name, ver = b["name"], b["version"]
                prefix = f"[{name}]  " if len(build_ids) > 1 else ""

                def status(label, d, t, prefix=prefix):
                    text = f"{prefix}{label}  {d * 100 // t}%" if t else f"{prefix}{label}…"
                    self.ui(lambda x=text: self.mods_status.configure(text=x))

                try:
                    md = self.build_mods_dir(b)
                    md.mkdir(parents=True, exist_ok=True)
                    reg = load_registry(md)
                    installed = []
                    install_project(pid, title, ver, md, reg, installed, status)
                    done.append(name)
                    done_ids.append(bid)
                    deps_all += [t for t, auto in installed if auto]
                except Exception as exc:
                    errors.append(f"{name}: {describe_error(exc)}")
            if done:
                where = f"«{done[0]}»" if len(done) == 1 else f"{len(done)} сборок"
                msg = f"Установлено: {title}  →  {where}"
                deps = sorted(set(deps_all))
                if deps:
                    msg += f"  +  {', '.join(deps)}"
                if errors:
                    msg += f"   (ошибок: {len(errors)})"
            else:
                msg = errors[0] if errors else "Не удалось установить мод"
        except Exception as exc:
            done_ids, msg = [], describe_error(exc)
        finally:
            self._installing.discard(pid)
        pick = done_ids[0] if (done_ids and select_flag) else None
        self.ui(lambda: self.mod_install_done(pid, bool(done_ids), msg, pick))

    def mod_install_done(self, pid, ok, msg, select_id=None):
        self.refresh_mod_button(pid)
        self.toast(msg, "ok" if ok else "err")
        self.mods_status.configure(text=msg)
        self.refresh_play_card()
        if select_id and select_id != self.cfg.get("selected_build"):
            self.select_build(select_id)
        elif self.mods_tab_name == "Установленные":
            self.mods_render_installed()
        if self.current_page == "builds":
            self.builds_render()

    # ----- установленные -----
    def mods_render_installed(self):
        for w in self.inst_list.winfo_children():
            w.destroy()
        md = self.mods_dir()
        top = ctk.CTkFrame(self.inst_list, fg_color="transparent")
        top.pack(fill="x", pady=(0, 6), padx=(0, 6))
        ctk.CTkLabel(top, text=(f"Сборка «{(self.current_build() or {}).get('name', '—')}»  ·  Minecraft {self.version}\n{md}" if md else "Папка игры ещё не выбрана"),
                     font=("Consolas", 11),
                     text_color=MUTED, anchor="w", wraplength=500, justify="left").pack(side="left")
        if md:
            ctk.CTkButton(top, text="📁  Открыть", width=110, height=34, corner_radius=10, fg_color=PANEL,
                          hover_color=CARD2, border_width=1, border_color=BORDER,
                          command=self.open_mods_folder).pack(side="right")
        files = []
        if md and md.exists():
            files = sorted((p for p in md.iterdir()
                            if p.is_file() and p.name.endswith((".jar", ".jar.disabled"))),
                           key=lambda p: p.name.lower())
        if not files:
            ctk.CTkLabel(self.inst_list, justify="center", font=("Segoe UI", 14), text_color=MUTED,
                         text="Здесь пока пусто.\nУстановите моды во вкладке «Каталог».").pack(pady=40)
            self.mods_status.configure(text="Установлено модов: 0")
            return
        reg = load_registry(md)
        by_file = {v.get("file"): v for v in reg["mods"].values()}
        for path in files:
            disabled = path.name.endswith(".disabled")
            base = path.name[:-9] if disabled else path.name
            self.installed_row(path, base, by_file.get(base), disabled)
        self.mods_status.configure(text=f"Установлено модов: {len(files)}")

    def installed_row(self, path, base, info, disabled):
        f = ctk.CTkFrame(self.inst_list, fg_color=CARD, corner_radius=14, border_width=1, border_color=BORDER)
        f.pack(fill="x", pady=4, padx=(0, 6))
        f.grid_columnconfigure(0, weight=1)
        title = (info or {}).get("title") or base[:-4]
        sub = base
        try:
            sub += f"   ·   {path.stat().st_size / 1024:.0f} КБ"
        except Exception:
            pass
        if info and info.get("auto"):
            sub += "   ·   зависимость"
        ctk.CTkLabel(f, text=title + ("   (отключён)" if disabled else ""), font=("Segoe UI", 14, "bold"),
                     text_color=MUTED if disabled else TEXT, anchor="w").grid(
            row=0, column=0, sticky="w", padx=18, pady=(12, 0))
        ctk.CTkLabel(f, text=sub, font=("Segoe UI", 11), text_color=MUTED, anchor="w").grid(
            row=1, column=0, sticky="w", padx=18, pady=(0, 12))
        sw = ctk.CTkSwitch(f, text="", width=46, progress_color=ACCENT,
                           command=lambda p=path: self.mod_toggle(p))
        if not disabled:
            sw.select()
        sw.grid(row=0, column=1, rowspan=2, padx=6)
        ctk.CTkButton(f, text="🗑", width=40, height=40, corner_radius=10, fg_color=PANEL,
                      hover_color="#4a1f24",
                      command=lambda p=path, b=base, t=title: self.mod_delete(p, b, t)).grid(
            row=0, column=2, rowspan=2, padx=(6, 16))

    def mod_toggle(self, path):
        try:
            if path.name.endswith(".disabled"):
                path.rename(path.with_name(path.name[:-9]))
            else:
                path.rename(path.with_name(path.name + ".disabled"))
        except Exception as exc:
            self.toast(f"Не удалось переключить мод: {exc}", "err")
        self.after(80, self.mods_render_installed)

    def mod_delete(self, path, base, title):
        if not messagebox.askyesno(APP_NAME, f"Удалить мод «{title}»?", parent=self):
            return
        try:
            path.unlink()
        except Exception as exc:
            self.toast(f"Не удалось удалить: {exc}", "err")
            return
        md = path.parent
        reg = load_registry(md)
        gone = [pid for pid, v in reg["mods"].items() if v.get("file") == base]
        for pid in gone:
            reg["mods"].pop(pid, None)
            btn = self.mod_buttons.get(pid)
            if btn is not None:
                self.set_mod_button(btn, False)
        try:
            save_registry(md, reg)
        except Exception:
            pass
        self.toast(f"Мод «{title}» удалён", sound=False)
        self.after(80, self.mods_render_installed)

    def open_mods_folder(self):
        md = self.mods_dir()
        if not md:
            return
        try:
            md.mkdir(parents=True, exist_ok=True)
            open_path(md)
        except Exception as exc:
            self.toast(f"Не удалось открыть папку: {exc}", "err")

    def build_about_page(self):
        page = ctk.CTkFrame(self.content, fg_color="transparent")
        self.header(page, "О лаунчере", f"{APP_NAME} v{APP_VERSION}")
        c = self.card(page)
        try:
            logo = rounded_avatar(icon_image(), 320, Image.LANCZOS)
            self._about_img = ctk.CTkImage(logo, logo, size=(160, 160))
            ctk.CTkLabel(c, text="", image=self._about_img).pack(anchor="w", padx=22, pady=(22, 0))
        except Exception:
            pass
        text = (f"Лёгкий лаунчер Minecraft: Java Edition.\n"
                f"Vanilla и Fabric, вход через Microsoft, офлайн-режим, автоустановка Java.\n\n"
                f"Версия лаунчера:  {APP_VERSION}\n"
                f"ОЗУ системы:  {self.total_ram / 1024:.1f} ГБ\n"
                f"Python:  {sys.version.split()[0]}")
        ctk.CTkLabel(c, text=text, justify="left", anchor="w", text_color=MUTED, wraplength=640,
                     font=("Segoe UI", 13)).pack(anchor="w", padx=22, pady=22)
        return page

    # ───── вспомогательное ─────
    # ───── звук ─────
    CLICKABLE = (ctk.CTkButton, ctk.CTkOptionMenu, ctk.CTkSwitch, ctk.CTkCheckBox)

    def _bind_sounds(self):
        self._nav_btns = {b for _, b in self.nav.values()}
        self.bind_all("<ButtonRelease-1>", self._on_click_sound, add="+")
        self.bind_all("<Enter>", self._on_hover_sound, add="+")

    def _clickable(self, w):
        for _ in range(5):
            if w is None:
                return None
            if isinstance(w, self.CLICKABLE):
                return w
            w = getattr(w, "master", None)
        return None

    def _is_disabled(self, btn):
        try:
            return str(btn.cget("state")) == "disabled"
        except Exception:
            return False

    def _on_click_sound(self, e):
        btn = self._clickable(e.widget)
        if btn is None or btn is self.play_btn or self._is_disabled(btn):
            return
        self.sound.play("page" if btn in self._nav_btns else "click")

    def _on_hover_sound(self, e):
        btn = self._clickable(e.widget)
        if btn is None:
            self._hover_btn = None
            return
        if btn is self._hover_btn:
            return
        self._hover_btn = btn
        if not self._is_disabled(btn):
            self.sound.play("hover", min_gap=0.08)

    def on_sound_toggle(self):
        self.sound.enabled = bool(self.sound_switch.get())

    def on_snow_toggle(self):
        self.banner.snow = bool(self.snow_switch.get())
        if self.banner.w:
            self.banner.rebuild()

    def on_volume_change(self, v):
        if self._vol_job:
            self.after_cancel(self._vol_job)
        self._vol_job = self.after(350, lambda: self.sound.set_volume(
            int(v), then=lambda: self.ui(lambda: self.sound.play("click"))))

    def after_intro(self):
        self._intro = False
        self.toast(f"С возвращением, {self.current_name()}!", sound=False)

    def toast(self, text, kind="ok", sound=True):
        color = {"ok": ACCENT, "err": ERR, "warn": WARN}.get(kind, ACCENT)
        if sound:
            self.sound.play("error" if kind == "err" else "notify")
        if self._toast is not None:
            try:
                self._toast.destroy()
            except Exception:
                pass
        f = ctk.CTkFrame(self, fg_color=CARD2, corner_radius=14, border_width=1, border_color=color)
        ctk.CTkLabel(f, text=text, font=("Segoe UI", 13), text_color=TEXT, wraplength=420,
                     justify="left").pack(padx=18, pady=12)
        f.place(relx=1.0, rely=1.0, x=-28, y=-28, anchor="se")
        self._toast = f
        self.after(4200, lambda fr=f: fr.destroy() if fr.winfo_exists() else None)

    def set_status(self, text):
        self._pending["status"] = text

    def set_progress(self, frac):
        frac = max(0.0, min(1.0, frac))
        self._last_prog = frac
        self.progress.set(frac)
        self.pct.configure(text=f"{int(frac * 100)}%" if frac > 0 else "")

    def log_write(self, text, level=None):
        self.logq.put((text, level))

    def open_game_dir(self):
        if not self.game_dir or not self.game_dir.exists():
            self.toast("Папка ещё не создана — нажмите «Играть» или выберите её в настройках", "warn")
            return
        path = str(self.game_dir)
        if sys.platform == "win32":
            os.startfile(path)
        elif sys.platform == "darwin":
            subprocess.Popen(["open", path])
        else:
            subprocess.Popen(["xdg-open", path])

    def sync_dir_ui(self):
        self.dir_label.configure(
            text=str(self.game_dir) if self.game_dir else "Не выбрана — лаунчер спросит при первом запуске")
        if self.cfg["ask_dir_each_time"]:
            self.ask_switch.select()
        else:
            self.ask_switch.deselect()

    def ask_game_dir(self, on_done, confirm_text="Установить и играть"):
        """Показывает окно выбора папки установки; после подтверждения вызывает on_done."""
        if self._dialog_open:
            return
        self._dialog_open = True
        initial = self.game_dir or default_game_dir()

        def ok(path, remember):
            self._dialog_open = False
            self.game_dir = path
            self.cfg["game_dir"] = str(path)
            self.cfg["ask_dir_each_time"] = not remember
            self.sync_dir_ui()
            on_done()

        def cancel():
            self._dialog_open = False

        FolderDialog(self, str(initial), not self.cfg["ask_dir_each_time"], ok, cancel, confirm_text)

    # ───── профиль и аватар ─────
    def current_name(self):
        if self.ms_login:
            return self.ms_login["name"]
        return self.name_entry.get().strip() or self.cfg["username"] or "Player"

    def on_name_change(self):
        if not self.ms_login:
            name = self.name_entry.get().strip()
            if name and name != self.cfg["username"]:
                self.cfg["username"] = name
                self.refresh_user_label()

    def refresh_user_label(self):
        name = self.current_name()
        if self.ms_login:
            mode = "Microsoft"
            hint = "Вы вошли в лицензионный аккаунт — можно играть на онлайн-серверах."
        else:
            mode = "Офлайн"
            hint = ("Офлайн-режим: одиночная игра и серверы без проверки лицензии. "
                    "Для онлайн-серверов войдите через Microsoft.")
        self.side_name.configure(text=name)
        self.side_mode.configure(text=mode)
        self.acc_name.configure(text=name)
        self.acc_badge.configure(text=mode)
        self.acc_hint.configure(text=hint)
        self.banner.set_greeting(f"{greeting()}, {name}")
        self.load_avatar(name)

    def load_avatar(self, name):
        token = object()
        self._avatar_token = token

        def work():
            img = None
            try:
                req = urllib.request.Request(f"https://minotar.net/helm/{quote(name)}/128.png",
                                             headers={"User-Agent": APP_NAME})
                with urllib.request.urlopen(req, timeout=6) as r:
                    img = Image.open(io.BytesIO(r.read())).convert("RGBA")
            except Exception:
                img = None
            if img is None:
                img = fallback_avatar(name)
            self.ui(lambda: self.apply_avatar(img, token))

        threading.Thread(target=work, daemon=True).start()

    def apply_avatar(self, img, token):
        if token is not self._avatar_token:
            return
        small = ctk.CTkImage(rounded_avatar(img, 88), rounded_avatar(img, 88), size=(44, 44))
        big = ctk.CTkImage(rounded_avatar(img, 192), rounded_avatar(img, 192), size=(96, 96))
        self._imgs = (small, big)
        self.side_avatar.configure(image=small)
        self.acc_avatar.configure(image=big)

    # ───── версии ─────
    def load_versions(self):
        try:
            self.all_versions = mll.utils.get_version_list()
        except Exception as exc:
            self.log_write(f"Не удалось получить список версий: {exc}", "err")
            self.ui(lambda: self.toast("Не удалось получить список версий Minecraft — проверьте интернет", "warn"))
            return
        self.ui(self.apply_version_filter)

    def apply_version_filter(self):
        allowed = {"release", "snapshot"} if self.snap_switch.get() else {"release"}
        self.version_ids = [v["id"] for v in self.all_versions if v["type"] in allowed]
        if not self.version_ids:
            return
        self.ensure_builds()  # первая сборка создаётся, как только известен список версий

    def open_version_picker(self, on_choose, current=None, allowed=None, parent=None):
        """Окно выбора версии Minecraft с поиском. Результат возвращается через on_choose."""
        order = {v["id"]: i for i, v in enumerate(self.all_versions)}
        if allowed is not None:
            ids = sorted(allowed, key=lambda x: (order.get(x, 10 ** 6), x))
        else:
            ids = list(self.version_ids)
        if not ids:
            self.toast("Список версий ещё не загружен", "warn")
            return
        parent = parent or self
        try:
            installed = ({v["id"] for v in mll.utils.get_installed_versions(str(self.game_dir))}
                         if self.game_dir else set())
        except Exception:
            installed = set()

        win = ctk.CTkToplevel(self)
        win.title("Выбор версии")
        win.geometry("380x540")
        win.configure(fg_color=BG)
        win.transient(parent)
        apply_icon(win)
        win.after(200, lambda: (win.grab_set(), win.focus_force()))

        def close():
            try:
                win.destroy()
            except Exception:
                pass
            if parent is not self:  # возвращаем фокус окну, из которого открыли выбор
                try:
                    parent.after(60, lambda: (parent.grab_set(), parent.focus_force()))
                except Exception:
                    pass

        win.protocol("WM_DELETE_WINDOW", close)
        win.bind("<Escape>", lambda _e: close())

        search = ctk.CTkEntry(win, placeholder_text="Поиск версии, например 1.20", height=42,
                              corner_radius=12, fg_color=PANEL, border_color=BORDER)
        search.pack(fill="x", padx=16, pady=(16, 10))
        lst = ctk.CTkScrollableFrame(win, fg_color=CARD, corner_radius=16, border_width=1,
                                     border_color=BORDER)
        lst.pack(fill="both", expand=True, padx=16, pady=(0, 16))

        def choose(v):
            on_choose(v)
            close()

        def render(_e=None):
            for w in lst.winfo_children():
                w.destroy()
            q = search.get().strip().lower()
            items = [v for v in ids if q in v.lower()][:60]
            for v in items:
                mark = "   ✓ установлена" if v in installed else ""
                ctk.CTkButton(lst, text=f"{v}{mark}", anchor="w", height=36, corner_radius=8,
                              fg_color=CARD2 if v == current else "transparent",
                              hover_color=CARD2, text_color=TEXT, font=("Segoe UI", 13),
                              command=lambda x=v: choose(x)).pack(fill="x", pady=1)
            if not items:
                ctk.CTkLabel(lst, text="Ничего не найдено", text_color=MUTED).pack(pady=20)

        search.bind("<KeyRelease>", render)
        render()
        search.focus()

    # ───── Microsoft ─────
    def microsoft_login(self):
        if not CLIENT_ID:
            self.toast("Укажите CLIENT_ID в начале файла, чтобы включить вход через Microsoft", "warn")
            return
        try:
            state = mll.microsoft_account.generate_state()
            verifier, challenge, method = mll.microsoft_account.generate_pkce_data()
            url = mll.microsoft_account.get_login_url(CLIENT_ID, REDIRECT_URL, state, challenge, method)
            webbrowser.open(url)
            redirected = simpledialog.askstring(
                APP_NAME, "После входа скопируйте адрес из браузера и вставьте сюда:", parent=self)
            if not redirected:
                return
            code = mll.microsoft_account.parse_auth_code_url(redirected, state)
            self.ms_login = mll.microsoft_account.complete_login(
                CLIENT_ID, None, REDIRECT_URL, code, verifier)
            self.cfg["ms_refresh_token"] = self.ms_login.get("refresh_token", "")
            self.after_login()
            self.toast(f"Добро пожаловать, {self.ms_login['name']}!")
        except Exception as exc:
            self.toast(f"Ошибка входа: {exc}", "err")

    def after_login(self):
        self.name_entry.configure(state="normal")
        self.name_entry.delete(0, "end")
        self.name_entry.insert(0, self.ms_login["name"])
        self.name_entry.configure(state="disabled")
        self.refresh_user_label()

    def refresh_microsoft(self):
        try:
            data = mll.microsoft_account.complete_refresh(
                CLIENT_ID, None, REDIRECT_URL, self.cfg["ms_refresh_token"])
            self.ms_login = data
            self.cfg["ms_refresh_token"] = data.get("refresh_token", "")
            self.ui(self.after_login)
            self.log_write(f"Сессия Microsoft восстановлена: {data['name']}", "ok")
        except Exception:
            self.cfg["ms_refresh_token"] = ""
            self.log_write("Сессия Microsoft истекла — войдите заново.", "warn")

    def logout(self):
        self.ms_login = None
        self.cfg["ms_refresh_token"] = ""
        self.name_entry.configure(state="normal")
        self.refresh_user_label()
        self.toast("Вы вышли из аккаунта")

    # ───── запуск игры ─────
    def on_play(self):
        if self.busy:
            return
        if not self.current_build():
            self.toast("Сначала создайте сборку на странице «Мои сборки»", "warn")
            return
        if not self.current_name():
            self.toast("Введите ник", "warn")
            return
        self.on_name_change()
        self.sound.play("play")
        if self.game_dir is None or self.cfg["ask_dir_each_time"]:
            self.ask_game_dir(self.begin_launch)
        else:
            self.begin_launch()

    def begin_launch(self):
        try:
            self.game_dir.mkdir(parents=True, exist_ok=True)
            self.save_config()
        except Exception as exc:
            self.toast(f"Не удалось создать папку игры: {exc}", "err")
            return
        warns = path_warnings(self.game_dir)
        for wmsg in warns:
            self.log_write("⚠ " + wmsg, "warn")
        if warns and not self._warned_path:
            self._warned_path = True
            self.toast(warns[0], "warn")
        self.busy = True
        self.play_btn.configure(state="disabled", text="ЗАГРУЗКА…")
        build = self.current_build()
        build["last_played"] = time.time()
        self.persist()
        threading.Thread(target=self.launch, args=(build,), daemon=True).start()

    def resolve_java(self, version, cb):
        """Находит Java или скачивает её от Mojang."""
        mc = str(self.game_dir)
        custom = self.cfg["java_path"]
        if custom:
            if Path(custom).exists():
                return custom
            raise RuntimeError("Указанный в настройках путь к Java не найден")
        try:
            info = mll.runtime.get_version_runtime_information(version, mc)
        except Exception:
            info = None
        name = info["name"] if info else "jre-legacy"
        exe = None
        try:
            exe = mll.runtime.get_executable_path(name, mc)
            if not exe:
                self.set_status("Скачивание Java…")
                self.log_write(f"Скачиваю Java ({name})…", "dim")
                mll.runtime.install_jvm_runtime(name, mc, callback=cb)
                exe = mll.runtime.get_executable_path(name, mc)
        except Exception as exc:
            self.log_write(f"Встроенная Java недоступна: {exc}", "warn")
        exe = exe or shutil.which("java")
        if not exe:
            raise RuntimeError("Java не найдена. Установите Java 21 или укажите путь в настройках.")
        return str(exe)

    def launch(self, build):
        version, loader = build["version"], build["loader"]
        st = {"max": 1}
        def on_progress(p):
            self._pending["progress"] = p / st["max"]

        cb = {
            "setStatus": lambda t: self.set_status(tr_status(str(t))),
            "setMax": lambda m: st.update(max=max(int(m), 1)),
            "setProgress": on_progress,
        }
        try:
            mc = str(self.game_dir)
            self.log_write(f"Папка игры: {self.game_dir}", "dim")
            self.log_write(f"Сборка «{build['name']}»: Minecraft {version} ({loader})…", "dim")
            self.set_status("Установка Minecraft…")
            mll.install.install_minecraft_version(version, mc, callback=cb)

            java = self.resolve_java(version, cb)
            self.log_write(f"Java: {java}", "dim")

            launch_id = version
            if loader == "Fabric":
                if not mll.fabric.is_minecraft_version_supported(version):
                    raise RuntimeError(f"Fabric не поддерживает версию {version}")
                self.set_status("Установка Fabric…")
                try:
                    mll.fabric.install_fabric(version, mc, callback=cb, java=java)
                except TypeError:
                    mll.fabric.install_fabric(version, mc, callback=cb)
                ids = [v["id"] for v in mll.utils.get_installed_versions(mc)]
                cand = [i for i in ids if i.startswith("fabric-loader-") and i.endswith("-" + version)]
                launch_id = sorted(cand)[-1] if cand else \
                    f"fabric-loader-{mll.fabric.get_latest_loader_version()}-{version}"

            name = self.current_name()
            if self.ms_login:
                options = {"username": self.ms_login["name"], "uuid": self.ms_login["id"],
                           "token": self.ms_login["access_token"]}
            else:
                options = {"username": name,
                           "uuid": str(uuid.uuid3(uuid.NAMESPACE_OID, "OfflinePlayer:" + name)),
                           "token": "0"}
            inst = self.build_dir(build)
            inst.mkdir(parents=True, exist_ok=True)
            if loader == "Fabric":
                (inst / "mods").mkdir(exist_ok=True)
                count = len(list((inst / "mods").glob("*.jar")))
                self.log_write(f"Моды в сборке: {count}", "dim")
            ram = int(build.get("ram") or self.cfg["ram"])
            jvm = [f"-Xmx{ram}M", f"-Xms{min(ram, 1024)}M"]
            user_jvm = self.cfg["jvm_args"].split() if self.cfg["jvm_args"] else []
            if build.get("fps_boost") and build.get("fps_jvm", True):
                boost = fps_jvm_args(user_jvm)
                if boost:
                    jvm += boost
                    self.log_write("⚡ FPS Boost: оптимизированные JVM-флаги", "dim")
            jvm += user_jvm
            options.update(jvmArguments=jvm, launcherName=APP_NAME, launcherVersion=APP_VERSION,
                           gameDirectory=str(inst), executablePath=java)

            cmd = mll.command.get_minecraft_command(launch_id, mc, options)
            if self.cfg["fullscreen"]:
                cmd.append("--fullscreen")

            flags = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0
            self.set_status("Игра запущена")
            self._pending["progress"] = None
            self.ui(lambda: self.set_progress(1.0))
            self.log_write(f"Запуск Minecraft ({launch_id}) · {ram / 1024:.1f} ГБ ОЗУ", "ok")
            self.ui(lambda: (self.toast("Игра запускается…", sound=False), self.sound.play("success")))

            if self.cfg["close_on_launch"]:
                subprocess.Popen(cmd, cwd=str(inst), stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                 creationflags=flags)
                self.ui(self.destroy)
                return

            proc = subprocess.Popen(cmd, cwd=str(inst), stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                    text=True, errors="replace", creationflags=flags)
            for line in proc.stdout:
                line = line.rstrip()
                level = "err" if ("ERROR" in line or "Exception" in line) else \
                        "warn" if "WARN" in line else None
                self.log_write(line, level)
            code = proc.wait()
            self.log_write(f"Игра закрыта (код {code}).", "ok" if code == 0 else "err")
            self.set_status("Готов к запуску")
        except Exception as exc:
            msg = f"{type(exc).__name__}: {exc}"
            self.log_write("Ошибка: " + msg, "err")
            self.log_write(traceback.format_exc(), "dim")
            self.set_status("Ошибка запуска")
            self.ui(lambda m=msg: self.toast(m, "err"))
        finally:
            self.busy = False
            self._pending["progress"] = None
            self.ui(lambda: (self.play_btn.configure(state="normal", text="ИГРАТЬ"),
                             self.set_progress(0)))


ICON_B64 = (
    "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"
    "1yfLbF8pu4q2T9ZfXqG+s2TVymXLV5z7dXKlHL2ydnJ0cHQlf7R09dSty6uXzuxS3l6nvP3AhLPt2DLZpei882D9rG0q9dvl04qp"
    "IZuN28CaVRzMMbWZHrWY2vxBABAZHZ2efi4rH685nsvHMSj09MvnL99NvXw5Pv7ytVoakWeM4dvjbyfVt6bUL+HXXo5NjE9cvMgn"
    "jY1xEeXlu8mx5wNvIgl1Tam6EiKRGkEi93swHEqNT7yNJMYnEom3E5NvfZdM4LcjifDIZPrNxFRidCg9Ekm9nZgC6be5UumRxNvp"
    "cd+tlrfjExMT4+P43enxlvTI+Ns30xNvPS228VRqfHJ60PFn4C0zhTcY6URiKuUYeTOSmpgejwV4IlazXHL2CFGgzYS/JnPAAQBi"
    "o6OjwnHeG0gLZDwffzcxNvsn46Pv9Hcyv/gc7+zd6MTMc9Sn0Ql7m0UPPPjLYnGMvxv3/dlmsTkcNteojQ+8yG5jf1n++hPDN+Rx"
    "OBxDEzH5lRhkHXJZee7b4Oj4qM/D3+KCksM16Ik4XA6Hb+jNW49NnjI0Oh4Lu3hGWBtf6c+/hjxtlj/+bPKMjsYcFq6EtrWQCj18"
    "mNPcSgD8gUDAxXOZR99NZK0HvNafxyZG1QOCPpq9YjA+MTY2MSYKMfbO+N74+NjYuwnjS5VY4dMEePso5uTtKKYFj5DKjiPl4MCD"
    "8dE38vndBBNcDPz07Vv1kQNgyZPVr43LM/h642/lF97I68jnN6NvMQPyKvyP+Gd8Qj1/YiJmD/IohI7m1nbebteSw33xphaTnwcy"
    "hn2JFBB4b0DJJsaNBzOf9Hj3+vX4P36D1jH+/muoBzOvwofv3lHiWa839m5cP2tcD+P58pg/4q9NjGe/Jr96q77zTr3bd7NfVj13"
    "ciIRcNgCfjgAk4k8AESoreVRW0crj1YNuXgUdeqtTMc4PyqsYXrj8k35yjD/dxhceHvN8u4oH6iFOC5lvn4tFc8xPoXvdiwzxHGM"
    "ynNHx+UV+JcP9Kvh5ca4ejzGCR8XXRqTl1cPR9VneRWuvo5lXlsr62sN1FvBN4Mhy0YUIRG0B21d/tZHrAc+fPSwRagwuLDZGuAB"
    "62F1DWV6hNvJeYOIfOSXr+TLNyMDVeWVVdXV1U9Z1+d48d54+vjx46cvjJ9mhvpZ5+OnM8P4ifEU/e0Xr42i+Wv+0S+b+Z/Ui2We"
    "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"
)


if __name__ == "__main__":
    if sys.platform == "win32":
        try:  # чтобы на панели задач была иконка лаунчера, а не Python
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("GlobaLauncher.Minecraft.Launcher")
        except Exception:
            pass
    GlobaLauncher().mainloop()

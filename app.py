'''MARD 221 拼豆库存看板 — 苹果风 · 画布直绘版

关键设计：
  · 全部内容画在单个 Canvas 上，没有常驻输入框 → 滚动不卡、不重绘
  · 需要输入时才在该位置浮出一个输入框，回车/点别处即提交
  · 自绘极简滚动指示条（无箭头、细窄、圆角）
  · 记住窗口最大化状态与大小
'''

import csv
import ctypes
import json
import os
import re
import shutil
import sys
import tkinter as tk
import uuid
from tkinter import (messagebox, filedialog, colorchooser)
from PIL import (Image, ImageDraw, ImageEnhance, ImageFilter, ImageTk)
from colors import COLORS, ROWS
CM_PER_PX = 0.2692307692307692
APP_NAME = 'MARD 221 拼豆库存'
FONT = 'Microsoft YaHei UI'
CELL_W, CELL_H = 64, 92
SW_W, SW_H = 58, 36
ROW_GAP = 10
X0, Y0 = 6, 6
DEFAULT_THEME = {'bg': '#f5f5f7', 'card': '#ffffff', 'field': '#f2f2f7', 'line': '#e3e3e8', 'accent': '#0a84ff', 'text': '#1d1d1f', 'sub': '#86868b'}
PRESETS = {'浅色': dict(DEFAULT_THEME), '暖米': {'bg': '#f7f2ea', 'card': '#fffdf9', 'field': '#f1e8db', 'line': '#e6dccd', 'accent': '#c07a2c', 'text': '#3a2f22', 'sub': '#95866f'}, '护眼绿': {'bg': '#eef3ec', 'card': '#fbfdfa', 'field': '#e3ebdf', 'line': '#d3dfcd', 'accent': '#3f7d4e', 'text': '#22301f', 'sub': '#71856a'}, '深色': {'bg': '#1c1c1e', 'card': '#2c2c2e', 'field': '#3a3a3c', 'line': '#3a3a3c', 'accent': '#0a84ff', 'text': '#f2f2f7', 'sub': '#9b9ba1'}}

def app_dir():
    if getattr(sys, 'frozen', False):
        return os.path.dirname(sys.executable)
    return os.path.dirname(os.path.abspath(__file__))

DATA_FILE = os.path.join(app_dir(), 'inventory.json')
CONF_FILE = os.path.join(app_dir(), 'settings.json')
PAPER_FILE = os.path.join(app_dir(), 'papers.json')

def hx(r, g, b):
    return f'#{r:02x}{g:02x}{b:02x}'

def to_rgb(color):
    c = color.lstrip('#')
    return int(c[0:2], 16), int(c[2:4], 16), int(c[4:6], 16)

def shade(color, k=0.86):
    r, g, b = to_rgb(color)
    return hx(max(0, min(255, int(r * k))), max(0, min(255, int(g * k))), max(0, min(255, int(b * k))))

def mix(a, b, t=0.5):
    ar, ag, ab = to_rgb(a)
    br, bg, bb = to_rgb(b)
    return hx(int(ar + (br - ar) * t), int(ag + (bg - ag) * t), int(ab + (bb - ab) * t))

def luminance(color):
    r, g, b = to_rgb(color)
    return 0.299 * r + 0.587 * g + 0.114 * b

def round_rect(cv, x1, y1, x2, y2, r, **kw):
    pts = [x1 + r, y1, x2 - r, y1, x2, y1, x2, y1 + r, x2, y2 - r, x2, y2, x2 - r, y2, x1 + r, y2, x1, y2, x1, y2 - r, x1, y1 + r, x1, y1]
    return cv.create_polygon(pts, smooth=True, **kw)

def set_dark_titlebar(win, dark):
    try:
        win.update_idletasks()
        hwnd = ctypes.windll.user32.GetParent(win.winfo_id())
        value = ctypes.c_int(1 if dark else 0)
        for attr in (20, 19):
            if ctypes.windll.dwmapi.DwmSetWindowAttribute(hwnd, attr, ctypes.byref(value), ctypes.sizeof(value)) == 0:
                return
    except Exception:
        return
    try:
        return
    except Exception:
        return

class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title(APP_NAME)
        self.minsize(1100, 620)
        self.theme = dict(DEFAULT_THEME)
        self.win_conf = {'zoomed': False, 'geometry': '1904x980'}
        self.warn_threshold = 0.25
        self.expanded_gid = None
        self.selected_items = []
        self.warn_unit = '袋'
        self.paper_cols = 5
        self._load_conf()
        self.data = {}
        self.cell_pos = {}
        self.row_codes = []
        self.text_items = {}
        self.editor = None
        self.editing = None
        self.warn_mode = False
        self.view = 'bead'
        self.papers = []
        self.paper_open = {}
        self._job = None
        self._dirty = False
        self._build()
        self._draw()
        self._load_data()
        self._load_papers()
        self._apply_chrome()
        self._restore_window()
        self.protocol('WM_DELETE_WINDOW', self._close)

    def _build(self):
        t = self.theme
        self.configure(bg=t['bg'])
        bar = tk.Frame(self, bg=t['bg'])
        bar.pack(side='top', fill='x', padx=20, pady=(14, 10))
        self.bar = bar
        self.lbl_title = tk.Label(bar, text=APP_NAME, font=(FONT, 15, 'bold'))
        self.lbl_title.pack(side='left')
        self.btn_warn = tk.Button(bar, text='显示告急', font=(FONT, 9), relief='flat', bd=0, padx=12, pady=4, cursor='hand2', command=self._toggle_warn)
        self.btn_paper = tk.Button(bar, text='切换库存', font=(FONT, 9), relief='flat', bd=0, padx=12, pady=4, cursor='hand2', command=self._show_paper)
        self.btn_paper.pack(side='left', padx=(18, 0))
        self.cols_label = tk.Label(bar, text='每行', font=(FONT, 9))
        self.cols_var = tk.StringVar(value='')
        self.cols_entry = tk.Entry(bar, textvariable=self.cols_var, width=3, font=(FONT, 9), relief='flat', bd=0, justify='center', highlightthickness=1)
        self.cols_entry.bind('<Return>', (lambda e: self._apply_cols()))
        self.cols_entry.bind('<FocusOut>', (lambda e: self._apply_cols()))
        self.cols_unit = tk.Label(bar, text='项', font=(FONT, 9))
        self.search_label = tk.Label(bar, text='搜索', font=(FONT, 9))
        self.search_var = tk.StringVar()
        self.search_entry = tk.Entry(bar, textvariable=self.search_var, width=16, font=(FONT, 9), relief='flat', bd=0, highlightthickness=1)
        self.search_var.trace_add('write', (lambda *a: self._on_search()))
        self.btn_clear = tk.Button(bar, text='✕', font=(FONT, 8), relief='flat', bd=0, cursor='hand2', padx=6, pady=2, command=(lambda: self.search_var.set('')))
        self.btn_warn.pack(side='left', padx=(8, 0))
        self.buttons = {}
        for key, text, primary, cmd in ('theme', '界面配色', False, self._theme_dialog), ('csv', '导出 CSV', False, self.export_csv), ('save', '保存', True, (lambda: self.save(True))):
            b = tk.Button(bar, text=text, font=(FONT, 9), relief='flat', bd=0, padx=14, pady=4, cursor='hand2', command=cmd)
            b.pack(side='right', padx=(8, 0))
            self.buttons[key] = b, primary
        self.btn_add_paper = tk.Button(bar, text='＋ 新增项目', font=(FONT, 9), relief='flat', bd=0, padx=14, pady=4, cursor='hand2', command=self._paper_dialog)
        holder = tk.Frame(self, bg=t['bg'])
        holder.pack(side='top', fill='both', expand=True, padx=10, pady=(0, 2))
        self.holder = holder
        self.canvas = tk.Canvas(holder, highlightthickness=0, bd=0, takefocus=True)
        self.canvas.pack(fill='both', expand=True)
        tbl = self.theme
        self.paper_holder = tk.Frame(holder, bg=tbl['bg'])
        self.paper_canvas = tk.Canvas(self.paper_holder, bg=tbl['bg'], highlightthickness=0, bd=0)
        self.paper_inner = tk.Frame(self.paper_canvas, bg=tbl['bg'])
        self.paper_canvas.pack(side='left', fill='both', expand=True)
        self._pwin = self.paper_canvas.create_window((0, 0), window=self.paper_inner, anchor='nw')
        self.paper_inner.bind('<Configure>', (lambda e: self.paper_canvas.configure(scrollregion=self.paper_canvas.bbox('all'))))
        self.paper_canvas.bind('<Configure>', self._on_paper_resize, add='+')
        self.paper_canvas.bind('<MouseWheel>', (lambda e: self.paper_canvas.yview_scroll(int(-e.delta / 120) * 2, 'units')))
        self.paper_inner.bind('<MouseWheel>', (lambda e: self.paper_canvas.yview_scroll(int(-e.delta / 120) * 2, 'units')))
        self.status = tk.Label(self, text='', font=(FONT, 8), anchor='w')
        self.status.pack(side='bottom', fill='x', padx=20, pady=(0, 6))
        wb = tk.Frame(bar, bg=t['bg'])
        self.warn_bar = wb
        self.lbl_thr = tk.Label(wb, text='告急阈值', font=(FONT, 8), bg=t['bg'], fg=t['sub'])
        self.lbl_thr.pack(side='left', padx=(0, 6))
        self.v_thr = tk.StringVar(value=f'{self.warn_threshold:g}')
        self.e_thr = tk.Entry(wb, textvariable=self.v_thr, width=5, font=(FONT, 8), justify='center', relief='flat', bd=0, bg=t['field'], fg=t['text'], insertbackground=t['text'], highlightthickness=1, highlightbackground=t['line'], highlightcolor=t['accent'])
        self.e_thr.pack(side='left', ipady=2)
        self.lbl_unit2 = tk.Label(wb, text='单位', font=(FONT, 8), bg=t['bg'], fg=t['sub'])
        self.lbl_unit2.pack(side='left', padx=(12, 6))
        self.v_unit = tk.StringVar(value=self.warn_unit)
        self.e_unit = tk.Entry(wb, textvariable=self.v_unit, width=4, font=(FONT, 8), justify='center', relief='flat', bd=0, bg=t['field'], fg=t['text'], insertbackground=t['text'], highlightthickness=1, highlightbackground=t['line'], highlightcolor=t['accent'])
        self.e_unit.pack(side='left', ipady=2)
        self.lbl_hint = tk.Label(wb, text='低于此值标红', font=(FONT, 7), bg=t['bg'], fg=t['sub'])
        self.lbl_hint.pack(side='left', padx=(10, 0))
        self.v_thr.trace_add('write', (lambda *a: self._on_warn_cfg()))
        self.v_unit.trace_add('write', (lambda *a: self._on_warn_cfg()))
        self.canvas.bind('<Button-1>', self._on_click)
        self.canvas.bind('<Configure>', (lambda e: self._update_overlay()))
        self.canvas.bind('<MouseWheel>', self._wheel)
        self.canvas.bind('<Shift-MouseWheel>', self._wheel_h)
        self.canvas.bind('<Button-4>', (lambda e: self._scroll(-1, 0)))
        self.canvas.bind('<Button-5>', (lambda e: self._scroll(1, 0)))
        self.bind('<Escape>', (lambda e: self._commit_editor(cancel=True)))
        self.bind('<Delete>', self._on_delete_key)
        self.bind_all('<ButtonRelease-1>', self._global_release, add='+')
        self.bind_all('<Button-1>', self._global_click, add='+')
        self._layout_bar()

    def _draw(self):
        t = self.theme
        cv = self.canvas
        cv.delete('all')
        self.text_items.clear()
        self.cell_pos.clear()
        self.row_codes = []
        bg = t['bg']
        dark = luminance(t['card']) < 128
        field_bg = t['field']
        field_line = mix(field_bg, t['text'], 0.22)
        swatch_border = shade(t['card'], 1.45) if dark else shade(t['card'], 0.9)
        warned = set()
        if self.warn_mode:
            warned = {c for c, rec in self.data.items()
                 if self._low_stock(rec.get('s'))}
        def dim(c):
            return mix(bg, c, 0.25)

        font_code = FONT, 7, 'bold'
        font_lbl = FONT, 7
        font_val = FONT, 8
        colours = {code: (r, g, b) for code, r, g, b in COLORS}
        idx = 0
        y = Y0
        for _start, end_code in ROWS:
            x = X0
            codes = []
            while idx < len(COLORS):
                code = COLORS[idx][0]
                r, g, b = colours[code]
                fill = hx(r, g, b)
                faded = bool(self.warn_mode and warned and code not in warned)
                sw_fill = dim(fill) if faded else fill
                sw_line = dim(swatch_border) if faded else swatch_border
                code_fill = '#1d1d1f' if luminance(fill) > 158 else '#ffffff'
                if faded:
                    code_fill = dim(code_fill)
                lbl_fill = dim(t['sub']) if faded else t['sub']
                fld_bg = dim(field_bg) if faded else field_bg
                fld_line = dim(field_line) if faded else field_line
                val_fill = dim(t['text']) if faded else t['text']
                round_rect(cv, x + 3, y + 4, x + 3 + SW_W, y + 4 + SW_H, 11, fill=sw_fill, outline=sw_line, width=1)
                cv.create_text(x + 3 + SW_W / 2, y + 4 + SW_H / 2, text=code, font=font_code, fill=code_fill)
                for field, label, top in (('b', '盒数', 43), ('s', '库存', 65)):
                    cv.create_text(x + 3, y + top + 8, text=label, anchor='w', font=font_lbl, fill=lbl_fill)
                    round_rect(cv, x + 27, y + top, x + 61, y + top + 17, 8, fill=fld_bg, outline=fld_line)
                    tid = cv.create_text(x + 44, y + top + 8.5, text='', font=font_val, fill=val_fill)
                    self.text_items[code, field] = tid
                self.cell_pos[code] = x, y
                codes.append(code)
                x += CELL_W
                idx += 1
                if code == end_code:
                    break
            self.row_codes.append(codes)
            y += CELL_H + ROW_GAP
            if idx >= len(COLORS):
                break
        self.content_w = X0 + max((len(r) for r in self.row_codes)) * CELL_W + 4
        self.content_h = y + 2
        cv.configure(scrollregion=(0, 0, self.content_w, self.content_h))
        self._refresh_values()
        self._update_overlay()
        self._refresh_warn()

    def _refresh_values(self):
        for code, rec in self.data.items():
            for field in ('b', 's'):
                tid = self.text_items.get((code, field))
                if tid:
                    self.canvas.itemconfigure(tid, text=rec.get(field, ''))

    def _low_stock(self, text):
        '''库存低于自定义阈值视为告急；空值或无法解析则忽略'''

        t = str(text or '').strip()
        for u in ('袋', '包', '盒', '张', '份'):
            t = t.replace(u, '')
        t = t.strip()
        if not t:
            return False
        try:
            return 0 <= float(t) < float(self.warn_threshold)
        except (TypeError, ValueError):
            return False

    def _on_warn_cfg(self):
        try:
            v = float(self.v_thr.get().strip())
            self.warn_threshold = max(0.0, v)
        except ValueError:
            pass
        u = self.v_unit.get().strip() or '袋'
        self.warn_unit = u
        self._save_conf()
        if self.warn_mode:
            self._draw()
            return
        self.status.configure(text=f'告急阈值：< {self.warn_threshold:g} {self.warn_unit}')

    def _toggle_warn(self):
        self.warn_mode = not self.warn_mode
        self._draw()

    def _refresh_warn(self):
        t = self.theme
        cv = self.canvas
        cv.delete('warn')
        if self.warn_mode:
            red = '#ff3b30'
            low = 0
            for code, rec in self.data.items():
                if self._low_stock(rec.get('s')):
                    low += 1
                    x, y = self.cell_pos[code]
                    round_rect(cv, x + 1, y + 2, x + 63, y + 86, 12, fill='', outline=red, width=2, tags='warn')
            self.btn_warn.configure(bg=red, fg='#ffffff', activebackground=shade(red, 0.88), activeforeground='#ffffff')
            thr = f'{self.warn_threshold:g} {self.warn_unit}'
            self.status.configure(text=f'告急 {low} 项（库存 < {thr}）' if low else f'没有告急色号（库存均 ≥ {thr}）')
        else:
            self.btn_warn.configure(bg=mix(t['bg'], t['text'], 0.1), fg=t['text'], activebackground=mix(t['bg'], t['text'], 0.18), activeforeground=t['text'])
            self.status.configure(text=f'告急标记已关闭 · 当前阈值 < {self.warn_threshold:g} {self.warn_unit}')
        cv.tag_raise('warn')

    def _update_overlay(self):
        cv = self.canvas
        cv.delete('ov')
        t = self.theme
        W, H = cv.winfo_width(), cv.winfo_height()
        if W <= 1 or H <= 1:
            return
        cw, ch = self.content_w, self.content_h
        bar = mix(t['bg'], t['text'], 0.38)
        track_w = 6
        ox, oy = cv.canvasx(0), cv.canvasy(0)
        if ch > H + 1:
            f0, f1 = cv.yview()
            top = oy + f0 * ch
            bottom = oy + f1 * ch
            x = ox + W - 11
            round_rect(cv, x, top, x + track_w, bottom, 2.5, fill=bar, outline='', tags='ov')
        if cw > W + 1:
            f0, f1 = cv.xview()
            left = ox + f0 * cw
            right = ox + f1 * cw
            y = oy + H - 11
            round_rect(cv, left, y, right, y + track_w, 2.5, fill=bar, outline='', tags='ov')

    def _scroll(self, dy, dx):
        if dy:
            self.canvas.yview_scroll(dy * 3, 'units')
        if dx:
            self.canvas.xview_scroll(dx * 3, 'units')
        self._update_overlay()

    def _wheel(self, ev):
        self.canvas.yview_scroll(int(-ev.delta / 120) * 3, 'units')
        self._update_overlay()

    def _wheel_h(self, ev):
        self.canvas.xview_scroll(int(-ev.delta / 120) * 3, 'units')
        self._update_overlay()

    def _hit(self, ev):
        cx = self.canvas.canvasx(ev.x)
        cy = self.canvas.canvasy(ev.y)
        for r, codes in enumerate(self.row_codes):
            top = Y0 + r * (CELL_H + ROW_GAP)
            if top <= cy <= top + CELL_H:
                col = int((cx - X0) // CELL_W)
                if 0 <= col < len(codes):
                    code = codes[col]
                    x, y = self.cell_pos[code]
                    field = None
                    if y + 43 <= cy <= y + 60:
                        field = 'b'
                    elif y + 65 <= cy <= y + 82:
                        field = 's'
                    return (code, field)
        return (None, None)

    def _on_click(self, ev):
        try:
            self.focus_set()
        except Exception:
            pass
        self._commit_editor()
        code, field = self._hit(ev)
        if code and field:
            self._open_editor(code, field)
            return
        self.canvas.focus_set()

    def _open_editor(self, code, field):
        x, y = self.cell_pos[code]
        top = 43 if field == 'b' else 65
        var = tk.StringVar(value=self.data.get(code, {}).get(field, ''))
        e = tk.Entry(self.canvas, textvariable=var, font=(FONT, 8), justify='center', relief='flat', bd=0, bg=self.theme['field'], fg=self.theme['text'], insertbackground=self.theme['text'], highlightthickness=1, highlightbackground=self.theme['accent'], highlightcolor=self.theme['accent'], width=4)
        self._editor_win = self.canvas.create_window(x + 44, y + top + 8.5, window=e, width=32, height=17)
        self.editor = e
        self.editing = code, field, var
        e.focus_set()
        e.select_range(0, 'end')
        e.bind('<Return>', (lambda ev: self._commit_editor()))
        e.bind('<Escape>', (lambda ev: self._commit_editor(cancel=True)))
        e.bind('<FocusOut>', (lambda ev: self._commit_editor()))
        e.bind('<KeyRelease>', (lambda ev: self._live_preview(code, field, var)))

    def _live_preview(self, code, field, var):
        tid = self.text_items.get((code, field))
        if tid:
            self.canvas.itemconfigure(tid, text=var.get())

    def _commit_editor(self, cancel=False):
        if not self.editor:
            return
        code, field, var = self.editing
        try:
            if not cancel:
                val = var.get().strip()
                self.data.setdefault(code, {'b': '', 's': ''})[field] = val
                self._mark_dirty()
            tid = self.text_items.get((code, field))
            if tid:
                self.canvas.itemconfigure(tid, text=self.data.get(code, {}).get(field, ''))
        except Exception:
            pass
        try:
            self.canvas.delete(self._editor_win)
            self.editor.destroy()
        except Exception:
            pass
        self.editor = None
        self.editing = None
        self.canvas.focus_set()
        if self.warn_mode:
            self._draw()
            return
        self._refresh_warn()

    def _apply_chrome(self):
        t = self.theme
        self.configure(bg=t['bg'])
        self.bar.configure(bg=t['bg'])
        self.holder.configure(bg=t['bg'])
        self.canvas.configure(bg=t['bg'])
        self.lbl_title.configure(bg=t['bg'], fg=t['text'])
        self.status.configure(bg=t['bg'], fg=t['sub'])
        for key, (b, primary) in self.buttons.items():
            if primary:
                b.configure(bg=t['accent'], fg='#ffffff', activebackground=shade(t['accent'], 0.88), activeforeground='#ffffff')
            else:
                b.configure(bg=mix(t['bg'], t['text'], 0.1), fg=t['text'], activebackground=mix(t['bg'], t['text'], 0.18), activeforeground=t['text'])
        if not self.warn_mode:
            self.btn_warn.configure(bg=mix(t['bg'], t['text'], 0.1), fg=t['text'], activebackground=mix(t['bg'], t['text'], 0.18), activeforeground=t['text'])
        try:
            self.warn_bar.configure(bg=t['bg'])
            for w in self.lbl_thr, self.lbl_unit2, self.lbl_hint:
                w.configure(bg=t['bg'], fg=t['sub'])
            for e in self.e_thr, self.e_unit:
                e.configure(bg=t['field'], fg=t['text'], insertbackground=t['text'], highlightbackground=t['line'], highlightcolor=t['accent'])
        except Exception:
            pass
        set_dark_titlebar(self, luminance(t['bg']) < 128)

    def _load_conf(self):
        if os.path.exists(CONF_FILE):
            with open(CONF_FILE, encoding='utf-8-sig') as f:
                d = json.load(f)
            for k in DEFAULT_THEME:
                if isinstance(d.get(k), str):
                    self.theme[k] = d[k]
            w = d.get('window') or {}
            if isinstance(w.get('zoomed'), bool):
                self.win_conf['zoomed'] = w['zoomed']
            if isinstance(w.get('geometry'), str):
                self.win_conf['geometry'] = w['geometry']
            thr = d.get('warn_threshold')
            if isinstance(thr, (int, float)):
                self.warn_threshold = float(thr)
            elif isinstance(thr, str) and thr.strip():
                try:
                    self.warn_threshold = float(thr.strip())
                except ValueError:
                    pass
            unit = d.get('warn_unit')
            if isinstance(unit, str) and unit.strip():
                self.warn_unit = unit.strip()
            try:
                pc = int(d.get('paper_cols', self.paper_cols))
                self.paper_cols = max(2, min(20, pc))
            except Exception:
                pass

    def _save_conf(self):
        d = dict(self.theme)
        d['window'] = self.win_conf
        d['warn_threshold'] = self.warn_threshold
        d['warn_unit'] = self.warn_unit
        d['paper_cols'] = self.paper_cols
        try:
            with open(CONF_FILE, 'w', encoding='utf-8') as f:
                json.dump(d, f, ensure_ascii=False, indent=1)
        except Exception:
            return

    def _apply_theme(self):
        self._commit_editor()
        self._draw()
        self._apply_chrome()
        self._update_overlay()

    def _restore_window(self):
        if self.win_conf.get('zoomed'):
            self.state('zoomed')
            return
        try:
            self.geometry(self.win_conf.get('geometry', '1904x980'))
            return
        except Exception:
            self.geometry('1904x980')

    def _keep_dialog_alive(self, win):
        '''Win+D / 最小化后回到程序时，把被藏起来的模态弹窗一起恢复，避免 grab 锁死整个程序'''

        def sync(*_):
            try:
                if not win.winfo_exists():
                    return
                w_state = win.state()
                r_state = self.state()
                if w_state == 'iconic' and r_state != 'iconic':
                    win.deiconify()
                    win.lift()
                    win.focus_force()
                elif r_state == 'iconic' and w_state != 'iconic' and win.winfo_viewable():
                    self.deiconify()
                    self.lift()
            except tk.TclError:
                pass

        def tick():
            sync()
            try:
                if win.winfo_exists():
                    win.after(300, tick)
            except tk.TclError:
                pass

        self.bind('<Map>', sync, add='+')
        win.bind('<Map>', sync, add='+')
        win.after(300, tick)

    def _theme_dialog(self):
        t = self.theme
        win = tk.Toplevel(self)
        win.title('界面配色')
        win.configure(bg=t['bg'])
        win.geometry('400x392')
        win.transient(self)
        win.grab_set()
        self._keep_dialog_alive(win)
        set_dark_titlebar(win, luminance(t['bg']) < 128)
        tmp = dict(t)
        swatches = {}
        def repaint():
            win.configure(bg=tmp['bg'])
            for w in win.winfo_children():
                if isinstance(w, (tk.Frame, tk.Label)):
                    w.configure(bg=tmp['bg'])
                    if isinstance(w, tk.Label):
                        w.configure(fg=tmp['text'])

        tk.Label(win, text='预设', font=(FONT, 9, 'bold'), bg=tmp['bg'], fg=tmp['text']).pack(anchor='w', padx=20, pady=(16, 6))
        pf = tk.Frame(win, bg=tmp['bg'])
        pf.pack(anchor='w', padx=20)
        def apply_preset(name):
            tmp.update(PRESETS[name])
            for k, btn in swatches.items():
                btn.configure(bg=tmp[k], fg='#1d1d1f' if luminance(tmp[k]) > 140 else '#ffffff')
            repaint()

        for name in PRESETS:
            tk.Button(pf, text=name, font=(FONT, 8), relief='flat', bd=0, bg=mix(t['bg'], t['text'], 0.1), fg=t['text'], padx=12, pady=4, cursor='hand2', command=(lambda n=name: apply_preset(n))).pack(side='left', padx=4)
        tk.Label(win, text='自定义', font=(FONT, 9, 'bold'), bg=tmp['bg'], fg=tmp['text']).pack(anchor='w', padx=20, pady=(18, 8))
        grid = tk.Frame(win, bg=tmp['bg'])
        grid.pack(anchor='w', padx=20, fill='x')
        def pick(key):
            _rgb, hexv = colorchooser.askcolor(color=tmp[key], parent=win, title='选择颜色')
            if hexv:
                tmp[key] = hexv
                swatches[key].configure(bg=hexv, fg='#1d1d1f' if luminance(hexv) > 140 else '#ffffff')

        rows = [('bg', '背景'), ('card', '色块描边'), ('field', '输入框'), ('line', '分隔线'), ('accent', '强调色'), ('text', '文字')]
        for i, (key, label) in enumerate(rows):
            tk.Label(grid, text=label, font=(FONT, 8), width=7, anchor='w', bg=tmp['bg'], fg=tmp['text']).grid(row=i, column=0, pady=4)
            b = tk.Button(grid, text=tmp[key], font=(FONT, 7), width=11, relief='flat', bd=0, bg=tmp[key], cursor='hand2', fg='#1d1d1f' if luminance(tmp[key]) > 140 else '#ffffff', command=(lambda k=key: pick(k)))
            b.grid(row=i, column=1, padx=8)
            swatches[key] = b
        bottom = tk.Frame(win, bg=tmp['bg'])
        bottom.pack(side='bottom', fill='x', padx=20, pady=14)
        def ok():
            self.theme.update(tmp)
            self._apply_theme()
            self._save_conf()
            win.destroy()

        tk.Button(bottom, text='应用', font=(FONT, 9), relief='flat', bd=0, bg=t['accent'], fg='#ffffff', padx=18, pady=5, cursor='hand2', command=ok).pack(side='right')
        tk.Button(bottom, text='取消', font=(FONT, 9), relief='flat', bd=0, bg=mix(t['bg'], t['text'], 0.1), fg=t['text'], padx=18, pady=5, cursor='hand2', command=win.destroy).pack(side='right', padx=(0, 10))

    def _load_papers(self):
        items = []
        if os.path.exists(PAPER_FILE):
            try:
                with open(PAPER_FILE, encoding='utf-8-sig') as f:
                    d = json.load(f)
                if isinstance(d, dict) and isinstance(d.get('items'), list):
                    items = d['items']
            except Exception:
                items = []
        self.papers = []
        for it in items:
            if not isinstance(it, dict):
                continue
            item = {'type': str(it.get('type', '')).strip() or '未命名', 'px_w': str(it.get('px_w', '')), 'px_h': str(it.get('px_h', '')), 'cm_w': str(it.get('cm_w', '')), 'cm_h': str(it.get('cm_h', '')), 'qty': str(it.get('qty', '')), 'note': str(it.get('note', ''))}
            if it.get('gid'):
                item['gid'] = str(it['gid'])
            if it.get('tex'):
                item['tex'] = str(it['tex'])
            self.papers.append(item)
            continue

    def _save_papers(self):
        try:
            with open(PAPER_FILE, 'w', encoding='utf-8') as f:
                json.dump({'items': self.papers}, f, ensure_ascii=False, indent=1)
        except Exception as e:
            messagebox.showerror(APP_NAME, f'纸张数据保存失败：{e}')

    def _show_paper(self):
        if self.view == 'paper':
            self._show_bead()
            return
        self._show_view('paper')

    def _show_bead(self):
        self._show_view('bead')

    def _layout_bar(self):
        '''按当前视图重排右簇按钮：新增纸张在最右'''

        fixed = [self.buttons['theme'][0], self.buttons['csv'][0], self.buttons['save'][0]]
        for b in [self.btn_add_paper, self.cols_label, self.cols_entry, self.cols_unit] + fixed:
            b.pack_forget()
        t = self.theme
        try:
            self.search_entry.configure(bg=t['field'], fg=t['text'], insertbackground=t['text'], highlightbackground=t['line'], highlightcolor=t['accent'])
            self.btn_clear.configure(bg=t['bg'], fg=t['sub'], activebackground=t['bg'], activeforeground=t['text'])
        except Exception:
            pass
        if self.view == 'paper':
            seq = fixed + [self.btn_add_paper, self.cols_unit, self.cols_entry, self.cols_label]
            self.btn_warn.pack_forget()
            self.warn_bar.pack_forget()
            self.search_label.configure(bg=t['bg'], fg=t['sub'])
            self.search_label.pack(side='left', padx=(14, 4))
            self.search_entry.pack(side='left', ipady=3)
            self.btn_clear.pack(side='left')
        else:
            seq = fixed
            self.search_entry.pack_forget()
            self.btn_clear.pack_forget()
            self.search_label.pack_forget()
            self.warn_bar.pack(side='left', padx=(12, 0))
        for b in seq:
            b.pack(side='right', padx=(8, 0))
        if self.view == 'paper':
            self.cols_label.configure(bg=t['bg'], fg=t['sub'])
            self.cols_unit.configure(bg=t['bg'], fg=t['sub'])
            self.cols_entry.configure(bg=t['field'], fg=t['text'], insertbackground=t['text'], highlightbackground=t['line'], highlightcolor=t['accent'])
            self.cols_var.set(str(self.paper_cols))

    def _show_view(self, name):
        self.view = name
        t = self.theme
        if name == 'paper':
            self.canvas.pack_forget()
            self.paper_holder.pack(fill='both', expand=True)
            self.btn_warn.pack_forget()
            self._layout_bar()
            self.bind_all('<MouseWheel>', self._paper_wheel)
            self.update_idletasks()
            self._render_papers()
            self.status.configure(text=f'纸张库存 · {len(self.papers)} 条记录 · {PAPER_FILE}')
            return
        self.paper_holder.pack_forget()
        self.canvas.pack(fill='both', expand=True)
        self._layout_bar()
        self.unbind_all('<MouseWheel>')
        self.btn_warn.pack(side='left', padx=(8, 0))
        self._update_overlay()
        self.status.configure(text=f'已载入 221 个色号的记录 · 数据：{DATA_FILE}')

    @staticmethod
    def _num(v):
        try:
            return float(str(v).strip())
        except Exception:
            return

    def _thumb(self, parent, w, h, size=64):
        '''按比例画纸张示意'''

        t = self.theme
        cv = tk.Canvas(parent, width=size, height=size, bg=t['card'], highlightthickness=0, bd=0)
        pw, ph = self._num(w), self._num(h)
        if not pw or not ph or pw <= 0 or ph <= 0:
            pw = ph = 1
        pad = 9
        scale = (size - pad * 2) / max(pw, ph)
        rw, rh = max(8, pw * scale), max(8, ph * scale)
        x0 = (size - rw) / 2
        y0 = (size - rh) / 2
        edge = mix(t['bg'], t['text'], 0.42)
        cv.create_rectangle(x0 + 2, y0 + 2, x0 + rw + 2, y0 + rh + 2, fill=mix(t['card'], t['text'], 0.08), outline='')
        cv.create_rectangle(x0, y0, x0 + rw, y0 + rh, fill='#ffffff', outline=edge, width=1)
        fold = min(12, rw * 0.3, rh * 0.3)
        cv.create_polygon(x0 + rw - fold, y0 + rh, x0 + rw, y0 + rh - fold, x0 + rw - fold, y0 + rh - fold, fill=mix(t['bg'], t['text'], 0.1), outline=edge)
        return cv

    MAX_PX = 190
    CARD_OFF = 14
    def _texture_path(self, gtype):
        base = os.path.join(app_dir(), 'textures', gtype + '.png')
        if os.path.exists(base):
            return base
        m = re.match('^(.*?) 副本\\d*$', gtype)
        if m:
            alt = os.path.join(app_dir(), 'textures', m.group(1) + '.png')
            if os.path.exists(alt):
                return alt
        return base

    def _paper_image(self, item, w, h, rotate=False, strong=False, alpha=1.0):
        '''布料图：柔和投影 + 纸张厚度，无描边'''

        gtype = item.get('type', '')
        w, h = max(8, int(w)), max(8, int(h))
        off = 16
        thick = 0
        img = Image.new('RGBA', (w + off * 2, h + off * 2), (0, 0, 0, 0))
        sh = Image.new('RGBA', img.size, (0, 0, 0, 0))
        ds = ImageDraw.Draw(sh)
        box_s = off - 1, off + 8, off + w, off + h + 8 + thick
        a1 = 34 if strong else 26
        if '圆' in gtype:
            ds.ellipse(box_s, fill=(0, 0, 0, a1))
        else:
            ds.rounded_rectangle(box_s, radius=10, fill=(0, 0, 0, a1))
        img.alpha_composite(sh.filter(ImageFilter.GaussianBlur(13)))
        sh2 = Image.new('RGBA', img.size, (0, 0, 0, 0))
        ds2 = ImageDraw.Draw(sh2)
        box_s2 = off + 1, off + 3, off + w + 1, off + h + 3 + thick
        if '圆' in gtype:
            ds2.ellipse(box_s2, fill=(0, 0, 0, 26 if strong else 18))
        else:
            ds2.rounded_rectangle(box_s2, radius=9, fill=(0, 0, 0, 26 if strong else 18))
        img.alpha_composite(sh2.filter(ImageFilter.GaussianBlur(4)))
        tex = self._texture_path(item.get('tex') or gtype)
        if tex and os.path.exists(tex):
            im = Image.open(tex).convert('RGB')
            if rotate:
                im = im.rotate(-90, expand=True)
            scale = max(w / im.width, h / im.height)
            im = im.resize((int(im.width * scale) + 1, int(im.height * scale) + 1), Image.LANCZOS)
            left = (im.width - w) // 2
            top = (im.height - h) // 2
            im = im.crop((left, top, left + w, top + h))
        else:
            im = Image.new('RGB', (w, h), '#e9e9ec')
        mask = Image.new('L', (w, h), 0)
        if '圆' in gtype:
            ImageDraw.Draw(mask).ellipse((0, 0, w - 1, h - 1), fill=255)
        else:
            ImageDraw.Draw(mask).rounded_rectangle((0, 0, w - 1, h - 1), radius=8, fill=255)
        img.paste(im, (off, off), mask)
        if alpha < 1.0:
            a_ch = img.getchannel('A').point((lambda v: int(v * alpha)))
            img.putalpha(a_ch)
        return ImageTk.PhotoImage(img)

    @staticmethod
    def _fmt_cm(px):
        return str(int(round(px * CM_PER_PX)))

    @classmethod
    def _cm_text(cls, px_w, px_h):
        w, h = cls._num_static(px_w), cls._num_static(px_h)
        if not w or not h:
            return '— cm'
        return f'{cls._fmt_cm(w)} × {cls._fmt_cm(h)} cm'

    @staticmethod
    def _num_static(v):
        try:
            return float(str(v).strip())
        except Exception:
            return

    def _src_path(self, key):
        return os.path.join(app_dir(), 'textures', '_src', key + '.png')

    def _tex_path(self, key):
        return os.path.join(app_dir(), 'textures', key + '.png')

    def _params_path(self):
        return os.path.join(app_dir(), 'textures', 'params.json')

    def _load_params(self):
        try:
            with open(self._params_path(), encoding='utf-8') as f:
                return json.load(f)
        except Exception:
            return {}

    def _save_params(self, data):
        try:
            os.makedirs(os.path.join(app_dir(), 'textures'), exist_ok=True)
            with open(self._params_path(), 'w', encoding='utf-8') as f:
                json.dump(data, f, ensure_ascii=False, indent=1)
        except Exception:
            return

    def _ensure_src(self, key):
        src = self._src_path(key)
        if os.path.exists(src):
            return src
        tex = self._tex_path(key)
        if os.path.exists(tex):
            os.makedirs(os.path.dirname(src), exist_ok=True)
            try:
                Image.open(tex).convert('RGB').resize((600, 600), Image.LANCZOS).save(src)
            except Exception:
                pass
            return src

    def _apply_texture(self, base, p):
        zoom = max(1.0, float(p.get('zoom', 1.0)))
        ox = float(p.get('ox', 0.0))
        oy = float(p.get('oy', 0.0))
        side = base.width / zoom
        cx = base.width / 2 + ox * (base.width - side) / 2
        cy = base.height / 2 + oy * (base.height - side) / 2
        half = side / 2
        cx = min(max(cx, half), base.width - half)
        cy = min(max(cy, half), base.height - half)
        im = base.crop((int(cx - half), int(cy - half), int(cx + half), int(cy + half))).resize((400, 400), Image.LANCZOS)
        b = float(p.get('bright', 0.0))
        sat = float(p.get('sat', 1.0))
        con = float(p.get('contrast', 1.0))
        if abs(b) > 0.01:
            im = ImageEnhance.Brightness(im).enhance(1 + b)
        if abs(sat - 1.0) > 0.01:
            im = ImageEnhance.Color(im).enhance(sat)
        if abs(con - 1.0) > 0.01:
            im = ImageEnhance.Contrast(im).enhance(con)
        return im

    def _rebuild_texture(self, key):
        src = self._ensure_src(key)
        if not src:
            return False
        p = self._load_params().get(key, {})
        try:
            base = Image.open(src).convert('RGB')
            self._apply_texture(base, p).save(self._tex_path(key))
            return True
        except Exception:
            return False

    def _copy_texture(self, src_key, dst_key):
        for sub in ('', '_src'):
            src = os.path.join(app_dir(), 'textures', sub, src_key + '.png')
            dst = os.path.join(app_dir(), 'textures', sub, dst_key + '.png')
            if os.path.exists(src):
                os.makedirs(os.path.dirname(dst), exist_ok=True)
                try:
                    shutil.copy2(src, dst)
                except Exception:
                    continue
        params = self._load_params()
        if src_key in params:
            if dst_key not in params:
                params[dst_key] = dict(params[src_key])
                self._save_params(params)

    def _ensure_ids(self):
        changed = False
        used = set()
        for it in self.papers:
            if not it.get('gid'):
                it['gid'] = 'p' + uuid.uuid4().hex[:8]
                changed = True
            if not it.get('tex'):
                base = it['type']
                if base not in used:
                    it['tex'] = base
                else:
                    key = base + '_' + uuid.uuid4().hex[:6]
                    self._copy_texture(base, key)
                    it['tex'] = key
                changed = True
            used.add(it['tex'])
        return changed

    @staticmethod
    def _fuzzy(text, query):
        if not query:
            return True
        t = str(text or '').lower()
        i = 0
        for ch in query.lower().strip():
            if ch == ' ':
                continue
            i = t.find(ch, i)
            if i < 0:
                return False
            i += 1
        return True

    def _apply_cols(self, *_):
        txt = str(self.cols_var.get()).strip()
        try:
            n = int(txt)
            if not 2 <= n <= 20:
                raise ValueError
        except Exception:
            self.cols_var.set(str(self.paper_cols))
        else:
            if n != self.paper_cols:
                self.paper_cols = n
                self._save_conf()
                if self.view == 'paper':
                    self._render_papers()
            self.cols_var.set(str(n))

    def _on_search(self):
        if self.view != 'paper':
            return
        if getattr(self, '_search_job', None):
            self.after_cancel(self._search_job)
        self._search_job = self.after(160, self._render_papers)

    def _render_papers(self):
        t = self.theme
        box = self.paper_inner
        try:
            keep_y = self.paper_canvas.canvasy(0)
        except Exception:
            keep_y = 0
        for w in box.winfo_children():
            w.destroy()
        self._cells = []
        self._marquee = None
        self._drag = None
        self._sel_shapes = []
        self._photo_pool = []
        if self._ensure_ids():
            self._save_papers()
        query = self.search_var.get() if hasattr(self, 'search_var') else ''
        shown = [it for it in self.papers if self._fuzzy(it['type'], query) or self._fuzzy(it.get('note', ''), query)]
        if not self.papers:
            tk.Label(box, text='还没有纸张，点右上角「＋ 新增纸张」添加', font=(FONT, 12), bg=t['bg'], fg=t['sub']).pack(pady=90)
            return
        if not shown:
            tk.Label(box, text=f'没有匹配「{query}」的纸张', font=(FONT, 12), bg=t['bg'], fg=t['sub']).pack(pady=90)
            return
        COLS = max(2, min(20, int(getattr(self, 'paper_cols', 5))))
        TEXT_H = 168
        avail = self.paper_canvas.winfo_width()
        if avail <= 1:
            avail = max(1000, self.winfo_width() - 60)
        unit_w = avail / COLS
        GAP = int(max(10, unit_w * 0.16))
        L = int((avail - GAP * (COLS + 1)) / COLS)
        L = max(90, min(340, L))
        def dims(it):
            pw, ph = self._num(it['px_w']), self._num(it['px_h'])
            if not pw or not ph or pw <= 0 or ph <= 0:
                return L, int(L * 0.72), False
            long_side, short_side = max(pw, ph), min(pw, ph)
            h = int(L * short_side / long_side)
            return L, max(66, min(L, h)), ph > pw

        groups, order = {}, []
        for it in shown:
            gid = it.get('gid')
            if gid not in groups:
                groups[gid] = []
                order.append(gid)
            groups[gid].append(it)
        expanded_keys = set()
        if getattr(self, 'expanded_gid', None):
            new_groups, new_order = {}, []
            for _gid in order:
                if _gid == self.expanded_gid:
                    for _it in groups[_gid]:
                        _k = 'exp_' + str(id(_it))
                        new_groups[_k] = [_it]
                        new_order.append(_k)
                        expanded_keys.add(_k)
                else:
                    new_groups[_gid] = groups[_gid]
                    new_order.append(_gid)
            groups, order = new_groups, new_order
        grid = tk.Frame(box, bg=t['bg'])
        grid.pack(anchor='nw')
        self._grid = grid
        self._gap = GAP
        rows = [order[i:i + COLS] for i in range(0, len(order), COLS)]
        y_cursor = 20
        total_w = 0
        for row_types in rows:
            row_max_h = 0
            for gid in row_types:
                items = groups[gid]
                row_max_h = max(row_max_h, max((dims(i)[1] for i in items)))
            row_h = row_max_h + TEXT_H
            for col, gid in enumerate(row_types):
                items = groups[gid]
                x = GAP + col * (L + GAP)
                cv = tk.Canvas(grid, width=L + 34, height=row_h, bg=t['bg'], highlightthickness=0, bd=0)
                cv.place(x=x, y=y_cursor)
                total_w = max(total_w, x + L)
                cell = {'gid': gid, 'items': items, 'cv': cv, 'x': x, 'y': y_cursor, 'w': L, 'h': row_h, 'cards': [], 'row_max_h': row_max_h}
                self._cells.append(cell)
                dimmed_group = bool(getattr(self, 'expanded_gid', None)) and gid not in expanded_keys
                n_stack = len(items)
                STEP_R = 0.13
                scale = 1.0 if n_stack == 1 else max(0.45, 1 - STEP_R * (n_stack - 1))
                max_h0 = max((dims(i)[1] for i in items))
                if n_stack > 1:
                    dx = (L - L * scale) / (n_stack - 1)
                    dy = (max_h0 - max_h0 * scale) / (n_stack - 1)
                else:
                    dx = dy = 0
                cell['hover'] = None
                for k, it in enumerate(items):
                    w0, h0, rot = dims(it)
                    w_px, h_px = int(w0 * scale), int(h0 * scale)
                    back = n_stack - 1 - k
                    ox = int(back * dx)
                    oy = int(row_max_h - h_px - back * dy)
                    photo = self._paper_image(it, w_px, h_px, rotate=rot, strong=n_stack > 1 and k < n_stack - 1, alpha=0.3 if dimmed_group else 1.0)
                    self._photo_pool.append(photo)
                    cv._photos = getattr(cv, '_photos', [])
                    cv._photos.append(photo)
                    img_x, img_y = ox - 1, oy + 3
                    ids = [cv.create_image(img_x, img_y, anchor='nw', image=photo)]
                    tx = 13
                    ty = row_max_h + 30
                    ids.append(cv.create_text(tx, ty, anchor='nw', text=it['type'], font=(FONT, 14, 'bold'), fill=t['text'], width=L - 4))
                    ids.append(cv.create_text(tx, ty + 30, anchor='nw', text=f'{it['px_w'] or '?'} × {it['px_h'] or '?'} px', font=(FONT, 11), fill=t['text']))
                    ids.append(cv.create_text(tx, ty + 56, anchor='nw', text=self._cm_text(it['px_w'], it['px_h']), font=(FONT, 9), fill=t['sub']))
                    ids.append(cv.create_text(tx + L - 4, ty + 1, anchor='ne', text=f'{it['qty'] or 0} 张', font=(FONT, 13, 'bold'), fill=t['accent']))
                    note = (it['note'] or '').strip()
                    if note:
                        ids.append(cv.create_text(tx, ty + 86, anchor='nw', text=note, font=(FONT, 9), fill=mix(t['sub'], t['text'], 0.55), width=L - 6))
                    cell['cards'].append({'ids': ids, 'item': it, 'box': (ox + 13, oy + 17, ox + 13 + w_px, oy + 17 + h_px), 'wx': w_px, 'hy': h_px, 'ix': img_x, 'iy': img_y, 'photo': photo, 'rot': rot, 'strong': n_stack > 1 and k < n_stack - 1})
                    continue
                total_qty = 0
                for _it in items:
                    _q = self._num(_it.get('qty'))
                    if _q:
                        total_qty += int(_q)
                for _card in cell['cards']:
                    _qid = _card['ids'][4] if len(_card['ids']) > 4 else None
                    if _qid is not None:
                        cv.itemconfigure(_qid, text=f'{total_qty} 张')
                cell['order'] = list(range(len(cell['cards'])))
                cell['front'] = len(cell['cards']) - 1
                for idx, card in enumerate(cell['cards']):
                    if idx != len(cell['cards']) - 1:
                        for tid in card['ids'][1:]:
                            cv.itemconfigure(tid, state='hidden')
                PAD = 14
                STEPS = [(1.0, 1.0), (0.972, 0.86), (0.94, 0.72), (0.915, 0.61), (0.9, 0.55)]
                def dim_photo(_card, ratio, alpha, _cell=cell):
                    key = 'dim', id(_card['item']), _card['wx'], _card['hy'], round(ratio, 3), round(alpha, 2)
                    cache = _cell.setdefault('dim', {})
                    if key not in cache:
                        img = self._paper_image(_card['item'], _card['wx'] * ratio, _card['hy'] * ratio, rotate=_card['rot'], strong=_card['strong'], alpha=alpha)
                        self._photo_pool.append(img)
                        cache[key] = img
                    return cache[key]

                def apply_state(_card, ratio, alpha, _cv=cv, _cell=cell):
                    cx = _card['ix'] + PAD + _card['wx'] / 2
                    cy = _card['iy'] + PAD + _card['hy'] / 2
                    nw, nh = _card['wx'] * ratio, _card['hy'] * ratio
                    nx, ny = cx - PAD - nw / 2, cy - PAD - nh / 2
                    _cv.itemconfigure(_card['ids'][0], image=dim_photo(_card, ratio, alpha, _cell))
                    _cv.coords(_card['ids'][0], nx, ny)
                    _card['hit'] = nx + PAD, ny + PAD, nx + PAD + nw, ny + PAD + nh

                def restore(_card, _cv=cv):
                    _cv.itemconfigure(_card['ids'][0], image=_card['photo'])
                    _cv.coords(_card['ids'][0], _card['ix'], _card['iy'])
                    _card['hit'] = _card['box']

                def animate_shrink(cards, hit, _cv=cv, _cell=cell):
                    if _cell.get('anim_job'):
                        try:
                            _cv.after_cancel(_cell['anim_job'])
                        except Exception:
                            pass
                        _cell['anim_job'] = None
                    seq = STEPS[1:]
                    def step(i=0):
                        ratio, alpha = seq[i]
                        for j, c in enumerate(cards):
                            if j == hit:
                                continue
                            apply_state(c, ratio, alpha, _cv, _cell)
                        if i + 1 < len(seq):
                            _cell['anim_job'] = _cv.after(26, (lambda: step(i + 1)))
                            return
                        _cell['anim_job'] = None

                    step()

                def activate(cards, hit, _cv=cv, _cell=cell):
                    order = _cell['order']
                    order.remove(hit)
                    order.append(hit)
                    _cell['hovered'] = hit
                    _cell['front'] = hit
                    for it_id in cards[hit]['ids']:
                        _cv.tag_raise(it_id)
                    prev = _cell.get('lifted')
                    if prev is not None and prev != hit and prev < len(cards):
                        pc = cards[prev]
                        _cv.coords(pc['ids'][0], pc['ix'], pc['iy'])
                    for j, c in enumerate(cards):
                        for tid in c['ids'][1:]:
                            _cv.itemconfigure(tid, state='normal' if j == hit else 'hidden')
                        if j == hit:
                            restore(c, _cv)
                    hc = cards[hit]
                    if len(cards) > 1:
                        _cv.coords(hc['ids'][0], hc['ix'] - 7, hc['iy'] - 7)
                        _cell['lifted'] = hit
                    else:
                        _cv.coords(hc['ids'][0], hc['ix'], hc['iy'])
                        _cell['lifted'] = None
                    animate_shrink(cards, hit, _cv, _cell)

                cell['activate'] = activate
                def on_motion(ev, _cv=cv, _cell=cell):
                    cards = _cell['cards']
                    if len(cards) < 2:
                        return
                    hit = None
                    for idx in reversed(_cell['order']):
                        b = cards[idx].get('hit') or cards[idx]['box']
                        if b[0] <= ev.x <= b[2]:
                            if b[1] <= ev.y <= b[3]:
                                hit = idx
                                break
                    if hit is None or hit == _cell.get('hovered'):
                        return
                    activate(cards, hit, _cv, _cell)

                def on_leave(ev, _cv=cv, _cell=cell):
                    if _cell.get('anim_job'):
                        try:
                            _cv.after_cancel(_cell['anim_job'])
                        except Exception:
                            pass
                        _cell['anim_job'] = None
                    _cell['hovered'] = None
                    _cell['lifted'] = None
                    for c in _cell['cards']:
                        restore(c, _cv)

                if dimmed_group:
                    def exit_expand(ev, _cv=cv):
                        self.expanded_gid = None
                        self._render_papers()

                    cv.bind('<ButtonPress-1>', exit_expand)
                else:
                    cv.bind('<Motion>', on_motion)
                    cv.bind('<Leave>', on_leave)
                def on_right(ev, _cv=cv, _cell=cell):
                    idx, card = self._card_at(_cell, ev)
                    if not card:
                        return
                    it = card['item']
                    menu = tk.Menu(self, tearoff=0)
                    menu.add_command(label='编辑纸张', command=(lambda: self._edit_item(it)))
                    menu.add_command(label='复制', command=(lambda: self._duplicate_item(it)))
                    gid = it.get('gid')
                    sibs = [x for x in self.papers if x.get('gid') == gid]
                    if len(sibs) > 1:
                        menu.add_separator()
                        menu.add_command(label='从堆叠中分离', command=(lambda: self._detach_item(it)))
                    sel = getattr(self, 'selected_items', [])
                    if len(sel) > 1:
                        if any((x is it for x in sel)):
                            menu.add_separator()
                            menu.add_command(label=f'删除选中的 {len(sel)} 项', command=self._delete_selected)
                    menu.add_separator()
                    menu.add_command(label='删除', command=(lambda: self._delete_paper(it)))
                    try:
                        menu.tk_popup(ev.x_root, ev.y_root)
                    finally:
                        menu.grab_release()

                cv.bind('<Button-3>', on_right)
                if dimmed_group:
                    continue
                cv.bind('<ButtonPress-1>', (lambda e, _cell=cell: self._paper_press(e, _cell)))
                cv.bind('<B1-Motion>', (lambda e, _cell=cell: self._paper_motion(e, _cell)))
                cv.bind('<ButtonRelease-1>', (lambda e, _cell=cell: self._paper_release(e, _cell)))
                cv.bind('<Double-Button-1>', (lambda e, _cell=cell: self._paper_double(e, _cell)))
                continue
            y_cursor += row_h + GAP
            continue
        total_h = y_cursor
        content_w = L * COLS + GAP * (COLS + 1)
        grid.configure(width=content_w, height=total_h + 10)
        region_h = total_h + 30
        self.paper_canvas.configure(scrollregion=(0, 0, content_w, region_h))
        self._refresh_selection()
        for w in grid.winfo_children():
            if w.winfo_class() == 'Frame':
                try:
                    w.destroy()
                except Exception:
                    continue
        self.paper_canvas.xview_moveto(0)
        if keep_y > 0:
            self.paper_canvas.yview_moveto(min(0.98, keep_y / max(1, region_h)))
            return
        self.paper_canvas.yview_moveto(0)

    def _card_at(self, cell, ev):
        cards = cell['cards']
        if not cards:
            return (None, None)
        order = cell.get('order') or list(range(len(cards)))
        for idx in reversed(order):
            b = cards[idx].get('hit') or cards[idx]['box']
            if b[0] <= ev.x <= b[2]:
                if b[1] <= ev.y <= b[3]:
                    return (idx, cards[idx])
        return (None, None)

    def _paper_press(self, ev, cell):
        self.focus_set()
        if self._drag is not None:
            self._clear_drag()
        for w in self._grid.winfo_children():
            if w.winfo_class() == 'Frame':
                try:
                    w.destroy()
                except Exception:
                    continue
        _idx, card = self._card_at(cell, ev)
        if not card:
            if getattr(self, 'expanded_gid', None):
                self.expanded_gid = None
                self._render_papers()
                return
            if not ev.state & 4:
                self.selected_items = []
                self._refresh_selection()
            return
        self._drag = {'card': card, 'cell': cell, 'x0': ev.x_root, 'y0': ev.y_root, 'moved': False, 'gap': None, 'bar': None, 'stack': None, 'ring': None}

    def _paper_motion(self, ev, cell):
        d = self._drag
        if not d:
            return
        if not ev.state & 256:
            self._clear_drag()
            return
        if not d['moved']:
            if abs(ev.x_root - d['x0']) + abs(ev.y_root - d['y0']) < 8:
                return
            d['moved'] = True
            try:
                cell['cv'].configure(cursor='fleur')
            except Exception:
                pass
        target = self._card_under_root(ev.x_root, ev.y_root)
        item = d['card']['item']
        if target and target is not item and target.get('type') == item.get('type') and target.get('gid') != item.get('gid'):
            d['stack'] = target
            self._clear_gap_bar()
            self._show_stack_ring(target)
            return
        d['stack'] = None
        self._clear_stack_ring()
        gap, x, score, gy, gh = self._nearest_gap(ev.x_root, ev.y_root)
        if gap is None:
            d['gap'] = None
            self._clear_gap_bar()
            return
        order = []
        for it in self.papers:
            if it.get('gid') not in order:
                order.append(it.get('gid'))
        cur_idx = order.index(item.get('gid')) if item.get('gid') in order else -1
        if gap in (cur_idx, cur_idx + 1):
            d['gap'] = None
            self._clear_gap_bar()
            return
        d['gap'] = gap
        self._show_gap_bar(gap, x)

    def _card_under_root(self, root_x, root_y):
        for cell in self._cells:
            cv = cell['cv']
            rx, ry = cv.winfo_rootx(), cv.winfo_rooty()
            lx, ly = root_x - rx, root_y - ry
            for card in cell['cards']:
                bx0, by0, bx1, by1 = card['box']
                if bx0 <= lx <= bx1:
                    if by0 <= ly <= by1:
                        return card['item']

    def _apply_marquee(self, m, ex, ey):
        '''框选：矩形（画布坐标）与所有卡片（grid 坐标）求交'''

        cell = m['cell']
        x0, x1 = sorted((m['x0'], ex))
        y0, y1 = sorted((m['y0'], ey))
        gx0, gy0 = cell['x'] + x0, cell['y'] + y0
        gx1, gy1 = cell['x'] + x1, cell['y'] + y1
        picked = []
        for c in self._cells:
            for card in c['cards']:
                bx0, by0, bx1, by1 = card.get('hit') or card['box']
                bx0 += c['x']
                bx1 += c['x']
                by0 += c['y']
                by1 += c['y']
                if not bx0 < gx1:
                    continue
                if not bx1 > gx0:
                    continue
                if not by0 < gy1:
                    continue
                if by1 > gy0:
                    picked.append(card['item'])
        self.selected_items = picked
        self._refresh_selection()

    def _nearest_gap(self, root_x, root_y):
        '''只在鼠标所在的那一行里找插入位置，避免跨行误判'''

        grid = self._grid
        gx = root_x - grid.winfo_rootx()
        gy = root_y - grid.winfo_rooty()
        cells = self._cells
        if not cells:
            return (None, 0, 1000000000.0, 0, 0)
        rows = {}
        for idx, c in enumerate(cells):
            rows.setdefault(c['y'], []).append(idx)
        target_row = None
        for y in sorted(rows):
            c0 = cells[rows[y][0]]
            if y <= gy:
                if not gy <= y + c0['h']:
                    continue
            target_row = y
            break
        if target_row is None:
            return (None, 0, 1000000000.0, 0, 0)
        row_idx = rows[target_row]
        row_h = cells[row_idx[0]]['h']
        cand = []
        for pos, ci in enumerate(row_idx):
            c = cells[ci]
            cand.append((ci, c['x'] - self._gap / 2))
        last = cells[row_idx[-1]]
        cand.append((row_idx[-1] + 1, last['x'] + last['w'] + self._gap / 2))
        best = None
        for gi, gxp in cand:
            score = abs(gx - gxp)
            if best is None or score < best[0]:
                best = score, gi, gxp
        return best[1], best[2], best[0], target_row, row_h

    def _show_gap_bar(self, gap, x):
        d = self._drag
        if d is None:
            return
        self._clear_gap_bar()
        cell = self._cells[gap] if gap < len(self._cells) else self._cells[-1]
        bar = tk.Frame(self._grid, bg=self.theme['accent'], width=4)
        bar.place(x=int(x) - 2, y=cell['y'], height=cell['h'] - 20)
        d['bar'] = bar

    def _clear_gap_bar(self):
        d = self._drag
        if d:
            if d.get('bar') is not None:
                try:
                    d['bar'].destroy()
                except Exception:
                    pass
                d['bar'] = None

    def _show_stack_ring(self, item):
        self._clear_stack_ring()
        for cell in self._cells:
            for card in cell['cards']:
                if card['item'] is item:
                    shape = self._draw_card_box(cell, card, width=2, tint=0.09)
                    if shape:
                        self._drag['ring'] = shape

    def _clear_stack_ring(self):
        d = self._drag
        if d:
            if d.get('ring') is not None:
                try:
                    d['ring'][0].delete(d['ring'][1])
                except Exception:
                    pass
                d['ring'] = None

    @staticmethod
    def _round_pts(x0, y0, x1, y1, r):
        pts = []
        for cx, cy, a0 in (x1 - r, y0 + r, -90), (x1 - r, y1 - r, 0), (x0 + r, y1 - r, 90), (x0 + r, y0 + r, 180):
            for i in range(7):
                ang = (a0 + i * 15) * 3.14159265 / 180
                pts.extend((cx + r * __import__('math').cos(ang), cy + r * __import__('math').sin(ang)))
        return pts

    def _on_delete_key(self, ev=None):
        if self.view == 'paper':
            if getattr(self, 'selected_items', None):
                self._delete_selected()

    def _global_click(self, ev=None):
        '''点击非输入类控件时，让输入框失焦'''

        if ev is None:
            return
        try:
            w = ev.widget
            if w.winfo_toplevel() is not self:
                return
            if w.winfo_class() in ('Entry', 'Text', 'Spinbox', 'Scale', 'TCombobox'):
                return
            self.focus_set()
            return
        except Exception:
            return

    def _global_release(self, ev=None):
        if self._drag is not None:
            self._clear_drag()
        for w in self._grid.winfo_children():
            if w.winfo_class() == 'Frame':
                try:
                    w.destroy()
                except Exception:
                    continue

    def _clear_drag(self):
        self._clear_gap_bar()
        self._clear_stack_ring()
        d = self._drag
        if d and d.get('cell'):
            try:
                d['cell']['cv'].configure(cursor='')
            except Exception:
                pass
            self._drag = None
            return
        self._drag = None

    def _paper_release(self, ev, cell):
        d = self._drag
        if not d:
            return
        if not d['moved']:
            self._clear_drag()
            ctrl = bool(ev.state & 4)
            if ctrl:
                self._toggle_selected(d['card']['item'])
                self._refresh_selection()
            else:
                self.selected_items = [d['card']['item']]
                self._select_card(d['card']['item'])
            act = cell.get('activate')
            if act:
                ids = d['card']['ids']
                try:
                    idx = next((i for i, c in enumerate(cell['cards']) if c['ids'] == ids))
                    act(cell['cards'], idx)
                except Exception:
                    pass
                else:
                    return

    def _move_item(self, item, gap):
        '''拖动：整组一起移动；拆分只走右键菜单'''

        gid = item.get('gid')
        block = [x for x in self.papers if x.get('gid') == gid]
        order = []
        for it in self.papers:
            if it.get('gid') not in order:
                order.append(it.get('gid'))
        target_gid = order[gap] if gap < len(order) else None
        if target_gid == gid:
            return
        if target_gid is None:
            dest = len(self.papers)
        else:
            dest = next((i for i, it in enumerate(self.papers)
                 if it.get('gid') == target_gid), len(self.papers))
        for it in block:
            try:
                self.papers.remove(it)
            except ValueError:
                continue
        if target_gid is not None:
            dest = next((i for i, it in enumerate(self.papers)
                 if it.get('gid') == target_gid), len(self.papers))
        else:
            dest = len(self.papers)
        for offset, it in enumerate(block):
            self.papers.insert(dest + offset, it)

    def _duplicate_item(self, it):
        copy = dict(it)
        copy['gid'] = 'p' + uuid.uuid4().hex[:8]
        src_key = it.get('tex') or it['type']
        new_key = it['type'] + '_' + uuid.uuid4().hex[:6]
        self._copy_texture(src_key, new_key)
        copy['tex'] = new_key
        self.papers.append(copy)
        self._save_papers()
        self._render_papers()
        self._toast('已复制')

    def _delete_selected(self):
        items = list(getattr(self, 'selected_items', []))
        if not items:
            return
        n = len(items)
        if not messagebox.askyesno(APP_NAME, f'删除选中的 {n} 项？'):
            return
        self.papers = [p for p in self.papers if not any((p is x for x in items))]
        self.selected_items = []
        self.selected_paper = None
        self._save_papers()
        self._render_papers()
        self._toast(f'已删除 {n} 项')

    def _detach_item(self, it):
        it['gid'] = 'p' + uuid.uuid4().hex[:8]
        self._save_papers()
        self._render_papers()
        self._toast('已分离')

    @staticmethod
    def _round_pts(x0, y0, x1, y1, r):
        import math
        pts = []
        for cx, cy, a0 in (x1 - r, y0 + r, -90), (x1 - r, y1 - r, 0), (x0 + r, y1 - r, 90), (x0 + r, y0 + r, 180):
            for i in range(7):
                ang = (a0 + i * 15) * math.pi / 180
                pts.extend((cx + r * math.cos(ang), cy + r * math.sin(ang)))
        return pts

    @staticmethod
    def _tint(c1, c2, k):
        a = [int(c1.lstrip('#')[i:i + 2], 16) for i in (0, 2, 4)]
        b = [int(c2.lstrip('#')[i:i + 2], 16) for i in (0, 2, 4)]
        return '#%02x%02x%02x' % tuple((int(a[i] + (b[i] - a[i]) * k) for i in range(3)))

    def _draw_card_box(self, cell, card, width=2, tint=0.07):
        x0, y0 = 2, 2
        x1 = cell['w'] + 24
        y1 = cell['h'] - 10
        pts = self._round_pts(x0, y0, x1, y1, 20)
        rid = cell['cv'].create_polygon(pts, outline=self.theme['accent'], width=width, fill=self._tint(self.theme['bg'], self.theme['accent'], tint))
        cell['cv'].tag_lower(rid)
        return cell['cv'], rid

    def _clear_sel_shapes(self):
        for cv, rid in getattr(self, '_sel_shapes', []):
            try:
                cv.delete(rid)
            except Exception:
                continue
        self._sel_shapes = []

    def _draw_sel_for(self, cell, card, width=2, tint=0.06):
        shape = self._draw_card_box(cell, card, width=width, tint=tint)
        if shape:
            self._sel_shapes.append(shape)
        return shape

    def _draw_sel_for_old(self, cell, card, width=2, tint=0.06):
        try:
            bb = self._card_bbox(cell['cv'], card)
            x0, y0, x1, y1 = bb if bb else card['box']
        except Exception:
            x0, y0, x1, y1 = card['box']
        pad = 8
        pts = self._round_pts(x0 - pad, y0 - pad, x1 + pad, y1 + pad, 18)
        rid = cell['cv'].create_polygon(pts, outline=self.theme['accent'], width=width, fill=self._tint(self.theme['bg'], self.theme['accent'], tint))
        cell['cv'].tag_lower(rid)
        self._sel_shapes.append((cell['cv'], rid))

    def _refresh_selection(self):
        self._clear_sel_shapes()
        if not self.selected_items:
            return
        want = {id(x) for x in self.selected_items}
        for cell in getattr(self, '_cells', []):
            for card in cell['cards']:
                if id(card['item']) in want:
                    self._draw_sel_for(cell, card)

    def _toggle_selected(self, item):
        if any((x is item for x in self.selected_items)):
            self.selected_items = [x for x in self.selected_items if x is not item]
            return
        self.selected_items.append(item)

    def _select_card(self, item):
        self.selected_paper = item
        if item not in self.selected_items:
            self.selected_items = [item]
        for shape in getattr(self, '_sel_shapes', []):
            try:
                shape[0].delete(shape[1])
            except Exception:
                continue
        self._sel_shapes = []
        for cell in getattr(self, '_cells', []):
            for card in cell['cards']:
                if card['item'] is item:
                    for it_id in card['ids']:
                        cell['cv'].tag_raise(it_id)
                    shape = self._draw_card_box(cell, card)
                    if shape:
                        self._sel_shapes = [shape]

    @staticmethod
    def _tint(c1, c2, k):
        a = [int(c1.lstrip('#')[i:i + 2], 16) for i in (0, 2, 4)]
        b = [int(c2.lstrip('#')[i:i + 2], 16) for i in (0, 2, 4)]
        return '#%02x%02x%02x' % tuple((int(a[i] + (b[i] - a[i]) * k) for i in range(3)))

    def _paper_double(self, ev, cell):
        idx, card = self._card_at(cell, ev)
        if not card:
            return
        self._clear_drag()
        it = card['item']
        gid = it.get('gid')
        if getattr(self, 'expanded_gid', None):
            self._edit_item(it)
            return
        self._edit_item(it)

    def _open_expand_window(self, gid):
        '''把一堆已堆叠的项平铺到一个居中的新窗口里'''

        items = [x for x in self.papers if x.get('gid') == gid]
        if len(items) <= 1:
            self._edit_item(items[0])
            return
        t = self.theme
        win = tk.Toplevel(self)
        gname = items[0]['type']
        win.title(f'展开 · {gname}（{len(items)} 项）')
        win.configure(bg=t['bg'])
        sw, sh = win.winfo_screenwidth(), win.winfo_screenheight()
        W, H = 1000, 640
        win.geometry(f'{W}x{H}+{(sw - W) // 2}+{(sh - H) // 2 - 20}')
        win.transient(self)
        win.grab_set()
        self._keep_dialog_alive(win)
        set_dark_titlebar(win, luminance(t['bg']) < 128)
        tk.Label(win, text='双击某项进入编辑 · 关闭窗口返回', font=(FONT, 9), bg=t['bg'], fg=t['sub']).pack(pady=(14, 6))
        holder = tk.Frame(win, bg=t['bg'])
        holder.pack(fill='both', expand=True, padx=20, pady=(0, 16))
        CARD_W = 220
        COLS = min(4, len(items))
        canvases = []
        photos = []
        grid = tk.Frame(holder, bg=t['bg'])
        grid.pack(anchor='n')
        def _h(it):
            pw, ph = self._num(it['px_w']), self._num(it['px_h'])
            if pw and ph and pw > 0 and ph > 0:
                return int(CARD_W * min(pw, ph) / max(pw, ph)), ph > pw
            return int(CARD_W * 0.72), False

        max_h = max((_h(x)[0] for x in items))
        for i, it in enumerate(items):
            h, rotated = _h(it)
            cell = tk.Canvas(grid, width=CARD_W + 24, height=max_h + 120, bg=t['bg'], highlightthickness=0, bd=0)
            cell.grid(row=i // COLS, column=i % COLS, padx=10, pady=8)
            photo = self._paper_image(it, CARD_W, h, rotate=rotated)
            photos.append(photo)
            cell.create_image(13, 8 + (max_h - h), anchor='nw', image=photo)
            tx = 16
            ty = max_h + 26
            cell.create_text(tx, ty, anchor='nw', text=it['type'], font=(FONT, 13, 'bold'), fill=t['text'], width=CARD_W - 10)
            cell.create_text(tx, ty + 26, anchor='nw', text=f'{it['px_w'] or '?'} × {it['px_h'] or '?'} px', font=(FONT, 10), fill=t['text'])
            cell.create_text(tx, ty + 48, anchor='nw', text=self._cm_text(it['px_w'], it['px_h']), font=(FONT, 9), fill=t['sub'])
            cell.create_text(tx + CARD_W - 6, ty + 2, anchor='ne', text=f'{it['qty'] or 0} 张', font=(FONT, 12, 'bold'), fill=t['accent'])
            if (it.get('note') or '').strip():
                cell.create_text(tx, ty + 70, anchor='nw', text=it['note'][:16], font=(FONT, 8), fill=t['sub'])
            cell.bind('<Double-Button-1>', (lambda e, _it=it, _w=win: self._edit_from_expand(_it, _w)))
            canvases.append(cell)
            continue
        win._photos = photos
        win._cells = canvases
        tk.Button(win, text='返回', font=(FONT, 9), relief='flat', bd=0, bg=t['bg'], fg=t['text'], padx=18, pady=5, cursor='hand2', command=win.destroy).pack(side='bottom', pady=10)
        win.bind('<Escape>', (lambda e: win.destroy()))

    def _edit_from_expand(self, item, win):
        try:
            win.destroy()
        except Exception:
            pass
        self._edit_item(item)

    def _paper_wheel(self, ev):
        if self.view != 'paper':
            return
        try:
            if ev.widget.winfo_toplevel() is not self:
                return
        except Exception:
            pass
        self.paper_canvas.yview_scroll(int(-ev.delta / 120) * 2, 'units')

    def _on_paper_resize(self, ev):
        if self.view != 'paper':
            return
        last = getattr(self, '_paper_w', 0)
        if abs(ev.width - last) < 60:
            return
        self._paper_w = ev.width
        if getattr(self, '_paper_job', None):
            self.after_cancel(self._paper_job)
        self._paper_job = self.after(220, self._render_papers)

    def _open_paper_editor(self, cv, ev, items):
        self._edit_item(items[0])

    def _edit_item(self, it):
        '''居中弹窗：左列字段，右列直接编辑填充图案'''

        t = self.theme
        key = it.get('tex') or it.get('type', '纸张')
        src = self._ensure_src(key)
        base_img = {'img': Image.open(src).convert('RGB') if src else None}
        p0 = self._load_params().get(key, {})
        cur = {'zoom': float(p0.get('zoom', 1.0)), 'ox': float(p0.get('ox', 0.0)), 'oy': float(p0.get('oy', 0.0)), 'bright': float(p0.get('bright', 0.0)), 'sat': float(p0.get('sat', 1.0)), 'contrast': float(p0.get('contrast', 1.0))}
        pw0, ph0 = self._num(it['px_w']), self._num(it['px_h'])
        ratio = min(pw0, ph0) / max(pw0, ph0) if pw0 and ph0 and pw0 > 0 and ph0 > 0 else 0.72
        VIEW_W = 340
        VIEW_H = max(110, int(VIEW_W * ratio))
        win = tk.Toplevel(self)
        win.title('编辑纸张')
        win.configure(bg=t['bg'])
        W, H = 900, 640
        sw, sh = win.winfo_screenwidth(), win.winfo_screenheight()
        win.geometry(f'{W}x{H}+{(sw - W) // 2}+{(sh - H) // 2 - 20}')
        win.transient(self)
        win.grab_set()
        self._keep_dialog_alive(win)
        set_dark_titlebar(win, luminance(t['bg']) < 128)
        body = tk.Frame(win, bg=t['bg'])
        body.pack(fill='both', expand=True, padx=24, pady=(18, 0))
        left = tk.Frame(body, bg=t['bg'])
        right = tk.Frame(body, bg=t['bg'])
        right.pack(side='right', fill='y', padx=(24, 0))
        left.pack(side='left', fill='both', expand=True)
        fields = {}
        def row(label, key_name, value):
            fr = tk.Frame(left, bg=t['bg'])
            fr.pack(fill='x', pady=4)
            tk.Label(fr, text=label, font=(FONT, 9), width=7, anchor='w', bg=t['bg'], fg=t['text']).pack(side='left')
            var = tk.StringVar(value=str(value))
            e = tk.Entry(fr, textvariable=var, font=(FONT, 9), relief='flat', bd=0, bg=t['field'], fg=t['text'], insertbackground=t['text'], highlightthickness=1, highlightbackground=t['line'], highlightcolor=t['accent'])
            e.pack(side='left', fill='x', expand=True, ipady=3)
            fields[key_name] = var

        row('类型', 'type', it['type'])
        row('宽 (px)', 'px_w', it['px_w'])
        row('高 (px)', 'px_h', it['px_h'])
        row('张数', 'qty', it['qty'])
        cm_hint = tk.Label(left, text='', font=(FONT, 8), bg=t['bg'], fg=t['sub'], anchor='w')
        cm_hint.pack(fill='x', padx=(64, 0))
        def upd_cm(*_):
            cm_hint.configure(text='≈ ' + self._cm_text(fields['px_w'].get(), fields['px_h'].get()))

        for k in ('px_w', 'px_h'):
            fields[k].trace_add('write', upd_cm)
        upd_cm()
        lf = tk.Frame(left, bg=t['bg'])
        lf.pack(fill='x', pady=(10, 4))
        tk.Label(lf, text='说明', font=(FONT, 9), width=7, anchor='nw', bg=t['bg'], fg=t['text']).pack(side='left', anchor='n')
        note_box = tk.Text(lf, height=6, wrap='word', font=(FONT, 9), relief='flat', bd=0, bg=t['field'], fg=t['text'], insertbackground=t['text'], highlightthickness=1, highlightbackground=t['line'], highlightcolor=t['accent'])
        note_box.pack(side='left', fill='x', expand=True)
        note_box.insert('1.0', it['note'] or '')
        cv = tk.Canvas(right, width=VIEW_W, height=VIEW_H, bg=t['field'], highlightthickness=1, highlightbackground=t['line'], bd=0, cursor='fleur')
        cv.pack()
        tk.Label(right, text='拖动画面移动 · 滚轮缩放', font=(FONT, 8), bg=t['bg'], fg=t['sub']).pack(pady=(6, 8))
        def geom():
            if base_img['img'] is None:
                return (1, 1, 1)
            zoom = max(1.0, min(3.0, cur['zoom']))
            side = base_img['img'].width / zoom
            cx = base_img['img'].width / 2 + cur['ox'] * (base_img['img'].width - side) / 2
            cy = base_img['img'].height / 2 + cur['oy'] * (base_img['img'].height - side) / 2
            half = side / 2
            cx = min(max(cx, half), base_img['img'].width - half)
            cy = min(max(cy, half), base_img['img'].height - half)
            return side, cx, cy

        def back_to_params(side, cx, cy):
            cur['zoom'] = base_img['img'].width / side
            span = (base_img['img'].width - side) / 2
            cur['ox'] = 0.0 if span <= 0.01 else (cx - base_img['img'].width / 2) / span
            if span <= 0.01:
                cur['oy'] = 0.0
                return
            cur['oy'] = (cy - base_img['img'].height / 2) / span

        def render(*_):
            cv.delete('all')
            if base_img['img'] is None:
                cv.create_text(VIEW_W // 2, VIEW_H // 2, text='还没有图案\n点下方「上传图片…」', fill=t['sub'], font=(FONT, 9), justify='center')
                return
            side, cx, cy = geom()
            im = base_img['img'].crop((int(cx - side / 2), int(cy - side / 2), int(cx + side / 2), int(cy + side / 2))).resize((VIEW_W, VIEW_H), Image.LANCZOS)
            if abs(cur['bright']) > 0.01:
                im = ImageEnhance.Brightness(im).enhance(1 + cur['bright'])
            if abs(cur['sat'] - 1.0) > 0.01:
                im = ImageEnhance.Color(im).enhance(cur['sat'])
            if abs(cur['contrast'] - 1.0) > 0.01:
                im = ImageEnhance.Contrast(im).enhance(cur['contrast'])
            photo = ImageTk.PhotoImage(im)
            cv.create_image(0, 0, anchor='nw', image=photo)
            cv.image = photo

        drag = {'x': 0, 'y': 0}
        def on_press(ev):
            drag['x'], drag['y'] = ev.x, ev.y

        def on_drag(ev):
            if base_img['img'] is None:
                return
            side, cx, cy = geom()
            k = side / VIEW_W
            cx -= (ev.x - drag['x']) * k
            cy -= (ev.y - drag['y']) * k
            half = side / 2
            cx = min(max(cx, half), base_img['img'].width - half)
            cy = min(max(cy, half), base_img['img'].height - half)
            drag['x'], drag['y'] = ev.x, ev.y
            back_to_params(side, cx, cy)
            render()

        def on_wheel(ev):
            if base_img['img'] is None:
                return
            side, cx, cy = geom()
            step = 1.12 if ev.delta > 0 else 0.8928571428571428
            cur['zoom'] = max(1.0, min(3.0, cur['zoom'] * step))
            back_to_params(base_img['img'].width / cur['zoom'], cx, cy)
            render()

        cv.bind('<ButtonPress-1>', on_press)
        cv.bind('<B1-Motion>', on_drag)
        cv.bind('<MouseWheel>', on_wheel)
        scales = {}
        def slider(label, k, lo, hi, res=0.02):
            fr = tk.Frame(right, bg=t['bg'])
            fr.pack(fill='x', pady=2)
            tk.Label(fr, text=label, font=(FONT, 9), width=5, anchor='w', bg=t['bg'], fg=t['text']).pack(side='left')
            sc = tk.Scale(fr, from_=lo, to=hi, resolution=res, orient='horizontal', showvalue=True, length=250, bg=t['bg'], fg=t['text'], troughcolor=t['field'], highlightthickness=0, bd=0, font=(FONT, 8), command=(lambda v, _k=k: _changed(_k, v)))
            sc.set(cur[k])
            sc.pack(side='left', fill='x', expand=True)
            scales[k] = sc

        def _changed(k, val):
            cur[k] = float(val)
            render()

        slider('亮度', 'bright', -0.6, 0.6, 0.02)
        slider('饱和度', 'sat', 0.0, 2.0, 0.05)
        slider('对比度', 'contrast', 0.5, 1.8, 0.05)
        tools = tk.Frame(right, bg=t['bg'])
        tools.pack(fill='x', pady=(10, 0))
        def reset_tex():
            cur.update({'zoom': 1.0, 'ox': 0.0, 'oy': 0.0, 'bright': 0.0, 'sat': 1.0, 'contrast': 1.0})
            for k, sc in scales.items():
                sc.set(cur[k])
            render()

        def do_upload():
            def after_upload():
                new_src = self._ensure_src(key)
                base_img['img'] = Image.open(new_src).convert('RGB') if new_src else None
                cur.update({'zoom': 1.0, 'ox': 0.0, 'oy': 0.0})
                render()

            self._upload_texture(it, win, on_done=after_upload)

        tk.Button(tools, text='上传图片…', font=(FONT, 9), relief='flat', bd=0, bg=mix(t['bg'], t['text'], 0.1), fg=t['text'], padx=12, pady=4, cursor='hand2', command=do_upload).pack(side='left')
        tk.Button(tools, text='重置图案', font=(FONT, 9), relief='flat', bd=0, bg=mix(t['bg'], t['text'], 0.1), fg=t['text'], padx=12, pady=4, cursor='hand2', command=reset_tex).pack(side='left', padx=(8, 0))
        bottom = tk.Frame(win, bg=t['bg'])
        bottom.pack(side='bottom', fill='x', padx=24, pady=16)
        def save():
            for k, v in fields.items():
                it[k] = v.get().strip()
            it['note'] = note_box.get('1.0', 'end').strip()
            pw, ph = self._num(it['px_w']), self._num(it['px_h'])
            if pw and ph:
                it['cm_w'] = self._fmt_cm(pw)
                it['cm_h'] = self._fmt_cm(ph)
            if base_img['img'] is not None:
                data = self._load_params()
                data[key] = dict(cur)
                self._save_params(data)
                self._rebuild_texture(key)
            self._save_papers()
            win.destroy()
            self._render_papers()

        def remove():
            if messagebox.askyesno(APP_NAME, f'删除「{it['type']}」这条记录？'):
                self.papers.remove(it)
                self._save_papers()
                win.destroy()
                self._render_papers()

        def duplicate():
            copy = dict(it)
            copy['gid'] = 'p' + uuid.uuid4().hex[:8]
            src_key = it.get('tex') or it['type']
            new_key = it['type'] + '_' + uuid.uuid4().hex[:6]
            self._copy_texture(src_key, new_key)
            copy['tex'] = new_key
            self.papers.append(copy)
            self._save_papers()
            win.destroy()
            self._render_papers()
            self._toast('已复制')

        tk.Button(bottom, text='删除', font=(FONT, 9), relief='flat', bd=0, bg=mix(t['bg'], t['text'], 0.1), fg='#ff3b30', padx=14, pady=5, cursor='hand2', command=remove).pack(side='left')
        tk.Button(bottom, text='复制', font=(FONT, 9), relief='flat', bd=0, bg=mix(t['bg'], t['text'], 0.1), fg=t['text'], padx=14, pady=5, cursor='hand2', command=duplicate).pack(side='left', padx=(8, 0))
        group = [x for x in self.papers if x.get('gid') == it.get('gid')] or [it]
        try:
            gi = group.index(it)
        except ValueError:
            gi = 0
        def next_item():
            for k, v in fields.items():
                it[k] = v.get().strip()
            it['note'] = note_box.get('1.0', 'end').strip()
            pw, ph = self._num(it['px_w']), self._num(it['px_h'])
            if pw and ph:
                it['cm_w'] = self._fmt_cm(pw)
                it['cm_h'] = self._fmt_cm(ph)
            if base_img['img'] is not None:
                data = self._load_params()
                data[key] = dict(cur)
                self._save_params(data)
                self._rebuild_texture(key)
            self._save_papers()
            win.destroy()
            nxt = group[(gi + 1) % len(group)]
            self._render_papers()
            self.after(80, (lambda: self._edit_item(nxt)))

        if len(group) > 1:
            tk.Button(bottom, text=f'切换下一张 ({gi + 1}/{len(group)})', font=(FONT, 9), relief='flat', bd=0, bg=mix(t['bg'], t['text'], 0.1), fg=t['text'], padx=14, pady=5, cursor='hand2', command=next_item).pack(side='left', padx=(8, 0))
        tk.Button(bottom, text='取消', font=(FONT, 9), relief='flat', bd=0, bg=mix(t['bg'], t['text'], 0.1), fg=t['text'], padx=16, pady=5, cursor='hand2', command=win.destroy).pack(side='right', padx=(0, 10))
        tk.Button(bottom, text='保存', font=(FONT, 9), relief='flat', bd=0, bg=t['accent'], fg='#ffffff', padx=22, pady=5, cursor='hand2', command=save).pack(side='right')
        render()

    def _texture_editor(self, item, parent=None):
        t = self.theme
        gtype = item.get('type', '纸张')
        key = item.get('tex') or gtype
        src = self._ensure_src(key)
        if not src:
            messagebox.showinfo(APP_NAME, '这个类型还没有填充图案，请先「上传图片…」')
            return
        base = Image.open(src).convert('RGB')
        p0 = self._load_params().get(gtype, {})
        cur = {'zoom': float(p0.get('zoom', 1.0)), 'ox': float(p0.get('ox', 0.0)), 'oy': float(p0.get('oy', 0.0)), 'bright': float(p0.get('bright', 0.0)), 'sat': float(p0.get('sat', 1.0)), 'contrast': float(p0.get('contrast', 1.0))}
        pw_, ph_ = self._num(item.get('px_w')), self._num(item.get('px_h'))
        if pw_ and ph_ and pw_ > 0 and ph_ > 0:
            ratio = min(pw_, ph_) / max(pw_, ph_)
        else:
            ratio = 0.72
        VIEW_W = 340
        VIEW = VIEW_W
        VIEW_H = max(110, int(VIEW_W * ratio))
        win = tk.Toplevel(self)
        win.title(f'编辑填充图案 · {gtype}')
        win.configure(bg=t['bg'])
        W, H = 620, 700
        sw, sh = win.winfo_screenwidth(), win.winfo_screenheight()
        win.geometry(f'{W}x{H}+{(sw - W) // 2}+{(sh - H) // 2 - 20}')
        win.transient(self)
        win.grab_set()
        self._keep_dialog_alive(win)
        set_dark_titlebar(win, luminance(t['bg']) < 128)
        cv = tk.Canvas(win, width=VIEW_W, height=VIEW_H, bg=t['field'], highlightthickness=1, highlightbackground=t['line'], bd=0, cursor='fleur')
        cv.pack(pady=(16, 6))
        tk.Label(win, text='拖动画面移动 · 滚轮缩放', font=(FONT, 8), bg=t['bg'], fg=t['sub']).pack()
        def geom():
            zoom = max(1.0, min(3.0, cur['zoom']))
            side = base.width / zoom
            cx = base.width / 2 + cur['ox'] * (base.width - side) / 2
            cy = base.height / 2 + cur['oy'] * (base.height - side) / 2
            half = side / 2
            cx = min(max(cx, half), base.width - half)
            cy = min(max(cy, half), base.height - half)
            return side, cx, cy

        def back_to_params(side, cx, cy):
            cur['zoom'] = base.width / side
            span = (base.width - side) / 2
            cur['ox'] = 0.0 if span <= 0.01 else (cx - base.width / 2) / span
            if span <= 0.01:
                cur['oy'] = 0.0
                return
            cur['oy'] = (cy - base.height / 2) / span

        def render():
            side, cx, cy = geom()
            im = base.crop((int(cx - side / 2), int(cy - side / 2), int(cx + side / 2), int(cy + side / 2))).resize((VIEW_W, VIEW_H), Image.LANCZOS)
            b, sat, con = cur['bright'], cur['sat'], cur['contrast']
            if abs(b) > 0.01:
                im = ImageEnhance.Brightness(im).enhance(1 + b)
            if abs(sat - 1.0) > 0.01:
                im = ImageEnhance.Color(im).enhance(sat)
            if abs(con - 1.0) > 0.01:
                im = ImageEnhance.Contrast(im).enhance(con)
            photo = ImageTk.PhotoImage(im)
            cv.delete('all')
            cv.create_image(0, 0, anchor='nw', image=photo)
            cv.image = photo

        drag = {'x': 0, 'y': 0}
        def on_press(ev):
            drag['x'], drag['y'] = ev.x, ev.y

        def on_drag(ev):
            side, cx, cy = geom()
            k = side / VIEW_W
            cx -= (ev.x - drag['x']) * k
            cy -= (ev.y - drag['y']) * k
            half = side / 2
            cx = min(max(cx, half), base.width - half)
            cy = min(max(cy, half), base.height - half)
            drag['x'], drag['y'] = ev.x, ev.y
            back_to_params(side, cx, cy)
            render()

        def on_wheel(ev):
            side, cx, cy = geom()
            step = 1.12 if ev.delta > 0 else 0.8928571428571428
            cur['zoom'] = max(1.0, min(3.0, cur['zoom'] * step))
            side2 = base.width / cur['zoom']
            back_to_params(side2, cx, cy)
            render()

        cv.bind('<ButtonPress-1>', on_press)
        cv.bind('<B1-Motion>', on_drag)
        cv.bind('<MouseWheel>', on_wheel)
        bar = tk.Frame(win, bg=t['bg'])
        bar.pack(fill='x', padx=26, pady=(12, 0))
        scales = {}
        def slider(label, key, lo, hi, res=0.02):
            fr = tk.Frame(bar, bg=t['bg'])
            fr.pack(fill='x', pady=2)
            tk.Label(fr, text=label, font=(FONT, 9), width=6, anchor='w', bg=t['bg'], fg=t['text']).pack(side='left')
            sc = tk.Scale(fr, from_=lo, to=hi, resolution=res, orient='horizontal', showvalue=True, length=380, bg=t['bg'], fg=t['text'], troughcolor=t['field'], highlightthickness=0, bd=0, font=(FONT, 8), command=(lambda v, k=key: _changed(k, v)))
            sc.set(cur[key])
            sc.pack(side='left', fill='x', expand=True)
            scales[key] = sc

        def _changed(key, val):
            cur[key] = float(val)
            render()

        slider('亮度', 'bright', -0.6, 0.6, 0.02)
        slider('饱和度', 'sat', 0.0, 2.0, 0.05)
        slider('对比度', 'contrast', 0.5, 1.8, 0.05)
        bottom = tk.Frame(win, bg=t['bg'])
        bottom.pack(side='bottom', fill='x', padx=26, pady=16)
        def reset():
            cur.update({'zoom': 1.0, 'ox': 0.0, 'oy': 0.0, 'bright': 0.0, 'sat': 1.0, 'contrast': 1.0})
            for k, sc in scales.items():
                sc.set(cur[k])
            render()

        def apply_it():
            data = self._load_params()
            data[key] = dict(cur)
            self._save_params(data)
            self._rebuild_texture(key)
            win.destroy()
            self._render_papers()
            self._toast('图案已更新')

        tk.Button(bottom, text='重置', font=(FONT, 9), relief='flat', bd=0, bg=mix(t['bg'], t['text'], 0.1), fg=t['text'], padx=14, pady=5, cursor='hand2', command=reset).pack(side='left')
        tk.Button(bottom, text='取消', font=(FONT, 9), relief='flat', bd=0, bg=mix(t['bg'], t['text'], 0.1), fg=t['text'], padx=16, pady=5, cursor='hand2', command=win.destroy).pack(side='right', padx=(0, 10))
        tk.Button(bottom, text='应用', font=(FONT, 9), relief='flat', bd=0, bg=t['accent'], fg='#ffffff', padx=20, pady=5, cursor='hand2', command=apply_it).pack(side='right')
        render()

    def _upload_texture(self, item, parent=None, on_done=None):
        from tkinter import filedialog
        gtype = item.get('type', '纸张')
        key = item.get('tex') or gtype
        path = filedialog.askopenfilename(title=f'为「{gtype}」选择填充图案', filetypes=[('图片', '*.png *.jpg *.jpeg *.webp *.bmp')], parent=parent)
        if not path:
            return
        try:
            tex_dir = os.path.join(app_dir(), 'textures')
            src_dir = os.path.join(tex_dir, '_src')
            os.makedirs(src_dir, exist_ok=True)
            im = Image.open(path).convert('RGB')
            side = min(im.size)
            left = (im.width - side) // 2
            top = (im.height - side) // 2
            base = im.crop((left, top, left + side, top + side)).resize((600, 600), Image.LANCZOS)
            base.save(os.path.join(src_dir, key + '.png'))
            self._rebuild_texture(key)
            self._render_papers()
            if on_done:
                on_done()
                return
        except Exception as e:
            messagebox.showerror(APP_NAME, f'上传失败：{e}')

    def _toggle_group(self, gtype):
        self.paper_open[gtype] = not self.paper_open.get(gtype, True)
        self._render_papers()

    def _paper_edit(self, item, key, val):
        item[key] = val
        self._mark_papers_dirty()

    def _mark_papers_dirty(self):
        if getattr(self, '_pjob', None):
            self.after_cancel(self._pjob)
        self._pjob = self.after(1000, self._save_papers)

    def _delete_paper(self, item):
        if messagebox.askyesno(APP_NAME, f'删除这条纸张记录？\n{item['type']} {item['px_w']}×{item['px_h']} px'):
            self.papers.remove(item)
            self._save_papers()
            self._render_papers()

    def _delete_group(self, gtype):
        n = sum((1 for i in self.papers if i['type'] == gtype))
        if messagebox.askyesno(APP_NAME, f'删除「{gtype}」全部 {n} 条记录？'):
            self.papers = [i for i in self.papers if i['type'] != gtype]
            self._save_papers()
            self._render_papers()

    def _paper_dialog(self):
        t = self.theme
        win = tk.Toplevel(self)
        win.title('新增项目')
        win.configure(bg=t['bg'])
        W, H = 460, 500
        sw, sh = win.winfo_screenwidth(), win.winfo_screenheight()
        win.geometry(f'{W}x{H}+{(sw - W) // 2}+{(sh - H) // 2 - 30}')
        win.transient(self)
        win.grab_set()
        self._keep_dialog_alive(win)
        set_dark_titlebar(win, luminance(t['bg']) < 128)
        fields = {}
        wrap = tk.Frame(win, bg=t['bg'])
        wrap.pack(fill='both', expand=True, padx=24, pady=(18, 0))
        def row(label, key, default=''):
            fr = tk.Frame(wrap, bg=t['bg'])
            fr.pack(fill='x', pady=5)
            tk.Label(fr, text=label, font=(FONT, 9), width=8, anchor='w', bg=t['bg'], fg=t['text']).pack(side='left')
            var = tk.StringVar(value=default)
            e = tk.Entry(fr, textvariable=var, font=(FONT, 9), relief='flat', bd=0, bg=t['field'], fg=t['text'], insertbackground=t['text'], highlightthickness=1, highlightbackground=t['line'], highlightcolor=t['accent'])
            e.pack(side='left', fill='x', expand=True, ipady=3)
            fields[key] = var
            return e

        row('类型', 'type')
        row('宽 (px)', 'px_w')
        row('高 (px)', 'px_h')
        row('张数', 'qty', '1')
        cm_hint = tk.Label(wrap, text='', font=(FONT, 8), bg=t['bg'], fg=t['sub'], anchor='w')
        cm_hint.pack(fill='x', padx=(76, 0))
        def upd_cm(*_):
            cm_hint.configure(text='≈ ' + self._cm_text(fields['px_w'].get(), fields['px_h'].get()))

        for k in ('px_w', 'px_h'):
            fields[k].trace_add('write', upd_cm)
        upd_cm()
        lf = tk.Frame(wrap, bg=t['bg'])
        lf.pack(fill='x', pady=(10, 4))
        tk.Label(lf, text='说明', font=(FONT, 9), width=8, anchor='nw', bg=t['bg'], fg=t['text']).pack(side='left', anchor='n')
        note_box = tk.Text(lf, height=4, wrap='word', font=(FONT, 9), relief='flat', bd=0, bg=t['field'], fg=t['text'], insertbackground=t['text'], highlightthickness=1, highlightbackground=t['line'], highlightcolor=t['accent'])
        note_box.pack(side='left', fill='x', expand=True)
        up = tk.Frame(wrap, bg=t['bg'])
        up.pack(fill='x', pady=(12, 0))
        tk.Label(up, text='填充图案', font=(FONT, 9), width=8, anchor='w', bg=t['bg'], fg=t['text']).pack(side='left')
        tk.Button(up, text='上传图片…', font=(FONT, 9), relief='flat', bd=0, bg=mix(t['bg'], t['text'], 0.1), fg=t['text'], padx=12, pady=4, cursor='hand2', command=(lambda: self._upload_texture({'type': fields['type'].get().strip() or '未命名'}, win))).pack(side='left')
        bottom = tk.Frame(win, bg=t['bg'])
        bottom.pack(side='bottom', fill='x', padx=24, pady=16)
        def ok():
            typ = fields['type'].get().strip() or '未命名'
            pw, ph = self._num(fields['px_w'].get()), self._num(fields['px_h'].get())
            item = {'type': typ, 'px_w': fields['px_w'].get().strip(), 'px_h': fields['px_h'].get().strip(), 'cm_w': self._fmt_cm(pw) if pw else '', 'cm_h': self._fmt_cm(ph) if ph else '', 'qty': fields['qty'].get().strip() or '0', 'note': note_box.get('1.0', 'end').strip()}
            self.papers.append(item)
            self._save_papers()
            win.destroy()
            if self.view != 'paper':
                self._show_view('paper')
            else:
                self._render_papers()
            self._toast('已添加')

        tk.Button(bottom, text='添加', font=(FONT, 9), relief='flat', bd=0, bg=t['accent'], fg='#ffffff', padx=20, pady=5, cursor='hand2', command=ok).pack(side='right')
        tk.Button(bottom, text='取消', font=(FONT, 9), relief='flat', bd=0, bg=mix(t['bg'], t['text'], 0.1), fg=t['text'], padx=18, pady=5, cursor='hand2', command=win.destroy).pack(side='right', padx=(0, 10))

    def _mark_dirty(self):
        self._dirty = True
        if self._job:
            self.after_cancel(self._job)
        self._job = self.after(1200, (lambda: self.save(False)))

    def _load_data(self):
        data = {}
        if os.path.exists(DATA_FILE):
            try:
                with open(DATA_FILE, encoding='utf-8-sig') as f:
                    data = json.load(f)
            except Exception:
                data = {}
        self.data = {}
        filled = 0
        for code, _r, _g, _b in COLORS:
            rec = data.get(code, {}) if isinstance(data.get(code), dict) else {}
            b = str(rec.get('b', '') or '')
            s = str(rec.get('s', '') or '')
            self.data[code] = {'b': b, 's': s}
            if b or s:
                filled += 1
        self._refresh_values()
        self.status.configure(text=f'已载入 {filled}/221 个色号的记录 · 数据：{DATA_FILE}')

    def save(self, manual=False):
        try:
            with open(DATA_FILE, 'w', encoding='utf-8') as f:
                json.dump(self.data, f, ensure_ascii=False, indent=1)
            self._dirty = False
            self.status.configure(text='已保存 inventory.json')
            if manual:
                self._toast('已保存')
                return
        except Exception as e:
            messagebox.showerror(APP_NAME, f'保存失败：{e}')

    def _toast(self, text):
        '''底部居中的胶囊提示，淡入 → 停留 → 淡出'''

        old = getattr(self, '_toast_win', None)
        if old is not None:
            try:
                old.destroy()
            except Exception:
                pass
            self._toast_win = None
        from PIL import ImageFont
        font_path = 'C:\\Windows\\Fonts\\msyh.ttc'
        font = ImageFont.truetype(font_path, 18)
        probe = ImageDraw.Draw(Image.new('RGBA', (10, 10)))
        tw, th = probe.textbbox((0, 0), text, font=font)[2:]
        w, h = tw + 46, 42
        img = Image.new('RGBA', (w, h), (0, 0, 0, 0))
        ImageDraw.Draw(img).rounded_rectangle((0, 0, w - 1, h - 1), radius=21, fill=(30, 30, 32, 238))
        ImageDraw.Draw(img).text(((w - tw) / 2, (h - th) / 2 - 3), text, font=font, fill=(255, 255, 255, 255))
        photo = ImageTk.PhotoImage(img)
        win = tk.Toplevel(self)
        win.overrideredirect(True)
        win.attributes('-topmost', True)
        key = '#010203'
        win.configure(bg=key)
        try:
            win.attributes('-transparentcolor', key)
        except Exception:
            pass
        lab = tk.Label(win, image=photo, bd=0, bg=key)
        lab.image = photo
        lab.pack()
        win.update_idletasks()
        rx = self.winfo_rootx() + (self.winfo_width() - w) // 2
        ry = self.winfo_rooty() + (self.winfo_height() - h) // 2
        win.geometry(f'+{rx}+{ry}')
        win.attributes('-alpha', 0.0)
        def fade_in(a=0.0):
            a = min(1.0, a + 0.18)
            try:
                win.attributes('-alpha', a)
            except Exception:
                pass
            else:
                if a < 1.0:
                    win.after(16, (lambda: fade_in(a)))
                    return

        def fade_out(a=1.0):
            a = max(0.0, a - 0.14)
            try:
                win.attributes('-alpha', a)
            except Exception:
                pass
            else:
                if a <= 0:
                    win.destroy()
                    self._toast_win = None
                    return
                win.after(16, (lambda: fade_out(a)))

        self._toast_win = win
        fade_in()
        win.after(650, fade_out)

    def export_html(self):
        '''导出单文件网页：手机/电脑浏览器都能打开，可直接上传到静态托管'''

        path = filedialog.asksaveasfilename(title='导出网页', defaultextension='.html', initialfile='拼豆库存.html', filetypes=[('网页文件', '*.html')])
        if not path:
            return
        import datetime
        data = [[code, hx(r, g, b), self.data.get(code, {}).get('b', ''), self.data.get(code, {}).get('s', '')] for code, r, g, b in COLORS]
        payload = json.dumps({'rows': [list(x) for x in ROWS], 'cells': data, 'theme': self.theme, 'low': self.warn_threshold, 'unit': self.warn_unit, 'ts': datetime.datetime.now().strftime('%Y-%m-%d %H:%M')}, ensure_ascii=False)
        html = HTML_TEMPLATE.replace('__DATA__', payload)
        try:
            with open(path, 'w', encoding='utf-8') as f:
                f.write(html)
            messagebox.showinfo(APP_NAME, f'已导出：\n{path}\n\n把这个文件上传到 Cloudflare Pages（或任意静态托管）即可让别人用链接访问。\n库存变动后重新导出、覆盖上传即可更新。')
        except Exception as e:
            messagebox.showerror(APP_NAME, f'导出失败：{e}')

    def export_csv(self):
        path = filedialog.asksaveasfilename(title='导出库存 CSV', defaultextension='.csv', initialfile='拼豆库存.csv', filetypes=[('CSV 文件', '*.csv')])
        if not path:
            return
        try:
            with open(path, 'w', encoding='utf-8-sig', newline='') as f:
                w = csv.writer(f)
                w.writerow(['色号', 'HEX', '盒数', '库存'])
                for code, r, g, b in COLORS:
                    rec = self.data.get(code, {})
                    w.writerow([code, hx(r, g, b), rec.get('b', ''), rec.get('s', '')])
            messagebox.showinfo(APP_NAME, f'已导出：\n{path}')
        except Exception as e:
            messagebox.showerror(APP_NAME, f'导出失败：{e}')

    def _close(self):
        self._commit_editor()
        try:
            self.win_conf['zoomed'] = self.state() == 'zoomed'
            if not self.win_conf['zoomed']:
                self.win_conf['geometry'] = self.geometry()
        except Exception:
            pass
        self._save_conf()
        if self._dirty:
            self.save(False)
        self.destroy()


HTML_TEMPLATE = '<!doctype html>\n<html lang="zh-CN">\n<head>\n<meta charset="utf-8">\n<meta name="viewport" content="width=device-width, initial-scale=1">\n<title>MARD 221 拼豆库存</title>\n<style>\n  :root{\n    --bg:#f5f5f7; --card:#ffffff; --field:#f2f2f7; --line:#e3e3e8;\n    --accent:#0a84ff; --text:#1d1d1f; --sub:#86868b;\n  }\n  *{box-sizing:border-box}\n  body{margin:0;background:var(--bg);color:var(--text);\n       font-family:-apple-system,BlinkMacSystemFont,"PingFang SC","Microsoft YaHei UI",sans-serif;\n       -webkit-font-smoothing:antialiased}\n  header{display:flex;align-items:center;gap:14px;padding:18px 22px 10px}\n  h1{font-size:19px;margin:0;letter-spacing:.2px}\n  .btn{border:0;background:rgba(0,0,0,.06);color:var(--text);padding:7px 14px;\n       border-radius:9px;font-size:13px;cursor:pointer}\n  .btn.on{background:#ff3b30;color:#fff}\n  .wrap{overflow:auto;padding:0 12px 26px}\n  .grid{display:grid;grid-template-columns:repeat(29,64px);gap:6px 0;\n        width:max-content;margin:0 auto}\n  .cell{padding:2px 1px}\n  .sw{height:36px;border-radius:11px;display:flex;align-items:center;justify-content:center;\n      font-size:10px;font-weight:600;border:1px solid rgba(0,0,0,.08);\n      transition:opacity .15s}\n  .row{display:flex;align-items:center;gap:2px;margin-top:3px}\n  .k{font-size:10px;color:var(--sub);width:22px}\n  .v{flex:1;background:var(--field);border:1px solid rgba(0,0,0,.10);border-radius:8px;\n     height:17px;line-height:15px;text-align:center;font-size:11px;transition:opacity .15s}\n  .cell.dim .sw,.cell.dim .k,.cell.dim .v{opacity:.25}\n  .cell.warn .sw{outline:2px solid #ff3b30;outline-offset:1px}\n  footer{padding:0 22px 22px;color:var(--sub);font-size:12px}\n  @media (max-width:760px){\n    header{padding:14px 14px 8px}\n    h1{font-size:15px}\n    .wrap{padding:0 8px 18px}\n  }\n</style>\n</head>\n<body>\n<header>\n  <h1>MARD 221 拼豆库存</h1>\n  <button class="btn" id="warn">显示告急</button>\n</header>\n<div class="wrap"><div class="grid" id="grid"></div></div>\n<footer id="ft"></footer>\n<script>\nconst DATA = __DATA__;\nconst LOW = (DATA.low !== undefined ? DATA.low : 0.25);\nconst grid = document.getElementById(\'grid\');\nlet warnOn = false;\n\nfunction num(s){\n  const t = String(s||\'\').replace(/[袋包盒\\s]/g,\'\');\n  if(!t) return null;\n  const v = parseFloat(t);\n  return isNaN(v) ? null : v;\n}\nfunction textColor(hex){\n  const r=parseInt(hex.slice(1,3),16), g=parseInt(hex.slice(3,5),16), b=parseInt(hex.slice(5,7),16);\n  return (0.299*r+0.587*g+0.114*b) > 158 ? \'#1d1d1f\' : \'#ffffff\';\n}\nDATA.cells.forEach(([code,hex,boxes,stock])=>{\n  const low = num(stock) !== null && num(stock) < LOW;\n  const cell = document.createElement(\'div\');\n  cell.className = \'cell\' + (low ? \' warn\' : \'\');\n  cell.dataset.low = low ? \'1\' : \'0\';\n  cell.innerHTML =\n    \'<div class="sw" style="background:\'+hex+\';color:\'+textColor(hex)+\'">\'+code+\'</div>\'+\n    \'<div class="row"><span class="k">盒数</span><span class="v">\'+boxes+\'</span></div>\'+\n    \'<div class="row"><span class="k">库存</span><span class="v">\'+stock+\'</span></div>\';\n  grid.appendChild(cell);\n});\ndocument.getElementById(\'ft\').textContent =\n  \'数据更新于 \' + DATA.ts + \' · 共 \' + DATA.cells.length + \' 个色号 · 告急阈值 < \'\n  + LOW + \' \' + (DATA.unit || \'袋\');\n\nconst btn = document.getElementById(\'warn\');\nbtn.onclick = ()=>{\n  warnOn = !warnOn;\n  btn.classList.toggle(\'on\', warnOn);\n  const cells = [...document.querySelectorAll(\'.cell\')];\n  const anyLow = cells.some(c=>c.dataset.low===\'1\');\n  cells.forEach(c=>{\n    c.classList.toggle(\'warn\', warnOn && c.dataset.low===\'1\');\n    c.classList.toggle(\'dim\', warnOn && anyLow && c.dataset.low!==\'1\');\n  });\n};\n</script>\n</body>\n</html>\n'

def enable_dpi():
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
        return
    except Exception:
        return

if __name__ == '__main__':
    enable_dpi()
    App().mainloop()

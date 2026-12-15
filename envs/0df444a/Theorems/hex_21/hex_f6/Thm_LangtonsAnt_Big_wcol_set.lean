-- Prove2me | Theorems.hex_21.hex_f6.Thm_LangtonsAnt_Big_wcol_set
-- name    : LangtonsAnt.Big.wcol_set
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:56.032508+00:00
-- url     : https://prove2.me/theorems/21f6fa13-34dd-55c2-af0a-f3427e47a3c4
-- title:
--   Color-update law for byte writes in the $1024 \times 1024$ window
-- statement:
--   Let $o, p, z : \mathrm{Cell}$, $g : \mathrm{ByteArray}$, $i \in \mathbb{N}$ with $\mathrm{Big.widx}\;o\;p = \mathrm{some}\;i$ and $h : i < g.\mathrm{size}$, and $v : \mathrm{UInt8}$. Writing byte $v$ at offset $i$ updates the decoded coloring $\mathrm{Big.wcol}$ only at $p$:
--
--   $$\mathrm{Big.wcol}\;o\;(g.\mathrm{set}\;i\;v\;h)\;z = \mathrm{if}\; z = p \;\mathrm{then}\; (v \ne 0) \;\mathrm{else}\; \mathrm{Big.wcol}\;o\;g\;z.$$
--
--   This characterizes single-cell color writes in the $1024 \times 1024$ byte-array simulator and window filler.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.FastBig` (lines 67–88).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/FastBig.lean#L67-L88

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
open LangtonsAnt LangtonsAnt.Big

theorem LangtonsAnt.Big.wcol_set (o : Cell) (g : ByteArray) (p : Cell) (i : Nat) (hi : widx o p = some i) (h : i < g.size)
    (v : UInt8) (z : Cell) : wcol o (g.set i v h) z = if z = p then (v != 0) else wcol o g z := by sorry

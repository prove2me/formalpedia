-- Prove2me | Theorems.hex_30.hex_3e.Thm_LangtonsAnt_wstep_black
-- name    : LangtonsAnt.wstep_black
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:43.55879+00:00
-- url     : https://prove2.me/theorems/303e1955-cb50-587e-aaa3-5dd5fbd8d214
-- title:
--   Black-cell transition soundness in the $512 \times 512$ byte window
-- statement:
--   Let $o, p : \mathrm{Cell}$, $g : \mathrm{ByteArray}$, $d : \mathrm{Dir}$, and $i \in \mathbb{N}$ with $\mathrm{widx}\;o\;p = \mathrm{some}\;i$, $h : i < g.\mathrm{size}$, and $(g[i] \ne 0) = \mathrm{true}$. Clearing byte $i$ to $0$, turning counter-clockwise to $d.\mathrm{left}$, and stepping forward abstracts to one Langton's ant step:
--
--   $$\mathrm{wabs}\;o\;(g.\mathrm{set}\;i\;0\;h)\;(p + d.\mathrm{left.vec})\;d.\mathrm{left} = \mathrm{step}\;(\mathrm{wabs}\;o\;g\;p\;d).$$
--
--   This verifies the black-cell case of single-step simulation in the $512 \times 512$ byte-array window.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Fast` (lines 121–143).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Fast.lean#L121-L143

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
open LangtonsAnt

theorem LangtonsAnt.wstep_black (o : Cell) (g : ByteArray) (p : Cell) (d : Dir) (i : Nat) (hi : widx o p = some i)
    (h : i < g.size) (hb : (g[i] != 0) = true) :
    wabs o (g.set i 0 h) (p + d.left.vec) d.left = step (wabs o g p d) := by sorry

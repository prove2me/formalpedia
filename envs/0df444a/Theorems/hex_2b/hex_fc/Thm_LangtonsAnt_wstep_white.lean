-- Prove2me | Theorems.hex_2b.hex_fc.Thm_LangtonsAnt_wstep_white
-- name    : LangtonsAnt.wstep_white
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:40.274604+00:00
-- url     : https://prove2.me/theorems/2bfca65f-2dc5-51be-8797-40a156bd2f89
-- title:
--   White-cell transition soundness in the $512 \times 512$ byte window
-- statement:
--   Let $o, p : \mathrm{Cell}$, $g : \mathrm{ByteArray}$, $d : \mathrm{Dir}$, and $i \in \mathbb{N}$ with $\mathrm{widx}\;o\;p = \mathrm{some}\;i$, $h : i < g.\mathrm{size}$, and $\neg((g[i] \ne 0) = \mathrm{true})$. Setting byte $i$ to $1$, turning clockwise to $d.\mathrm{right}$, and stepping forward abstracts to one Langton's ant step:
--
--   $$\mathrm{wabs}\;o\;(g.\mathrm{set}\;i\;1\;h)\;(p + d.\mathrm{right.vec})\;d.\mathrm{right} = \mathrm{step}\;(\mathrm{wabs}\;o\;g\;p\;d).$$
--
--   This verifies the white-cell case of single-step simulation in the $512 \times 512$ byte-array window.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Fast` (lines 145–167).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Fast.lean#L145-L167

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
open LangtonsAnt

theorem LangtonsAnt.wstep_white (o : Cell) (g : ByteArray) (p : Cell) (d : Dir) (i : Nat) (hi : widx o p = some i)
    (h : i < g.size) (hb : ¬ (g[i] != 0) = true) :
    wabs o (g.set i 1 h) (p + d.right.vec) d.right = step (wabs o g p d) := by sorry

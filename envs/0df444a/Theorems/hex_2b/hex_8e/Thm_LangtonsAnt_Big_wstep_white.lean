-- Prove2me | Theorems.hex_2b.hex_8e.Thm_LangtonsAnt_Big_wstep_white
-- name    : LangtonsAnt.Big.wstep_white
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:58.382021+00:00
-- url     : https://prove2.me/theorems/2b8e48b3-f9ea-597d-889f-ea7d4d4dd1bf
-- title:
--   White-cell transition soundness in the $1024 \times 1024$ byte window
-- statement:
--   Let $o, p : \mathrm{Cell}$, $g : \mathrm{ByteArray}$, $d : \mathrm{Dir}$, and $i \in \mathbb{N}$ with $\mathrm{Big.widx}\;o\;p = \mathrm{some}\;i$, $h : i < g.\mathrm{size}$, and $\neg((g[i] \ne 0) = \mathrm{true})$. Setting byte $i$ to $1$, turning right to $d.\mathrm{right}$, and stepping forward abstracts to one Langton's ant step:
--
--   $$\mathrm{Big.wabs}\;o\;(g.\mathrm{set}\;i\;1\;h)\;(p + d.\mathrm{right.vec})\;d.\mathrm{right} = \mathrm{step}\;(\mathrm{Big.wabs}\;o\;g\;p\;d).$$
--
--   This verifies the white-cell case of single-step simulation in the $1024 \times 1024$ byte-array window.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.FastBig` (lines 127–149).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/FastBig.lean#L127-L149

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
open LangtonsAnt LangtonsAnt.Big

theorem LangtonsAnt.Big.wstep_white (o : Cell) (g : ByteArray) (p : Cell) (d : Dir) (i : Nat) (hi : widx o p = some i)
    (h : i < g.size) (hb : ¬ (g[i] != 0) = true) :
    wabs o (g.set i 1 h) (p + d.right.vec) d.right = step (wabs o g p d) := by sorry

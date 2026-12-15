-- Prove2me | Theorems.hex_0c.hex_6f.Thm_LangtonsAnt_moveCell_par
-- name    : LangtonsAnt.moveCell_par
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:04.809842+00:00
-- url     : https://prove2.me/theorems/0c6f70da-8355-5268-920e-ae939fee1f96
-- title:
--   Piecewise cell displacement for ordered parallel stretches
-- statement:
--   Let $L : \mathrm{Leveling}$, seams $a, b \in \mathbb{Z}$ with $a \le b$, counts $n_1, n_2 \in \mathbb{N}$, and $z \in \mathbb{Z}^2$. Composing the inner displacement at $b$ with the outer displacement at $a$ partitions cells into three level regimes:
--
--   $$\mathrm{moveCell}\bigl(L, a, n_1, \mathrm{moveCell}(L, b, n_2, z)\bigr) = \begin{cases} z & \text{if } L.\mathrm{lev}(z) < a, \\ z + n_1 \cdot L.u & \text{if } a \le L.\mathrm{lev}(z) < b, \\ z + n_2 \cdot L.u + n_1 \cdot L.u & \text{if } b \le L.\mathrm{lev}(z). \end{cases}$$
--
--   This gives the explicit coordinate map describing black-cell placements in parallel two-parameter families.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 2029–2043).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L2029-L2043

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.moveCell_par {L : Leveling} {a b : Int} (hab : a ≤ b) (n₁ n₂ : Nat) (z : Cell) :
    moveCell L a n₁ (moveCell L b n₂ z) =
      if L.lev z < a then z
      else if L.lev z < b then z + Cell.nsmul n₁ L.u
      else z + Cell.nsmul n₂ L.u + Cell.nsmul n₁ L.u := by sorry

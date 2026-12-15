-- Prove2me | Theorems.hex_11.hex_4d.Thm_LangtonsAnt_blank_grid_highway
-- name    : LangtonsAnt.blank_grid_highway
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:38.538042+00:00
-- url     : https://prove2.me/theorems/114d708b-1341-53c2-97c0-831800f77b27
-- title:
--   Blank-grid highway theorem (onset at step $9{,}976$)
-- statement:
--   Starting from the all-white grid (`blank`, ant at $(0,0)$ facing north), Langton's ant enters the period-$104$ diagonal highway with drift $(-2,-2)$ at step $9{,}976$, and no earlier step satisfies the $104$-step shift:
--
--   $$\left(\forall n \ge 9976,\; p_{n + 104} = p_n + (-2,-2)\right) \;\land\; p_{9975 + 104} \ne p_{9975} + (-2,-2).$$
--
--   This establishes the classical blank-grid highway behavior with exact onset time purely inside Lean's kernel.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/BlankGrid.lean#L148-L153

import Definitions.hex_4a.hex_6e.Def_LangtonsAnt_BlankGrid
open LangtonsAnt

theorem LangtonsAnt.blank_grid_highway :
    (∀ n, 9976 ≤ n → (run (n + 104) blank).pos = (run n blank).pos + ⟨-2, -2⟩) ∧
    (run (9975 + 104) blank).pos ≠ (run 9975 blank).pos + ⟨-2, -2⟩ := by sorry

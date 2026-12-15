-- Prove2me | Theorems.hex_39.hex_1b.Thm_LangtonsAnt_check0_sound
-- name    : LangtonsAnt.check0_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:35.989632+00:00
-- url     : https://prove2.me/theorems/391b9cdd-6d39-5d21-9430-1ff8d32eaba4
-- title:
--   Soundness of the executable single-state highway checker
-- statement:
--   Let $\mathrm{cells} : \mathrm{List}\;\mathrm{Cell}$, $w : \mathrm{Drift}$, and $\mathrm{final} \in \mathbb{N}$. If `check0 cells w final = true` (verifying a half-strip highway certificate after $P \cdot \mathrm{final}$ steps), then the initial state `ofCells cells` reaches the period-$P$ highway with drift $w$:
--
--   $$\mathrm{ReachesHighway}\; w\; (\mathrm{ofCells}\; \mathrm{cells}).$$
--
--   This provides the zero-stretch base case of the executable highway-certification pipeline.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.check0_sound` in `LangtonsAnt.Checker` (lines 762–771).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L762-L771

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.check0_sound {cells : List Cell} {w : Drift} {final : Nat} (h : check0 cells w final = true) :
    ReachesHighway w (ofCells cells) := by sorry

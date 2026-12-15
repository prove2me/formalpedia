-- Prove2me | Theorems.hex_34.hex_fc.Thm_LangtonsAnt_period_iter
-- name    : LangtonsAnt.period_iter
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:36.502848+00:00
-- url     : https://prove2.me/theorems/34fc8877-a3f9-5a8e-84a6-a49a9c537db8
-- title:
--   Iteration of eventual periodic drift across $m$ periods
-- statement:
--   Let $\sigma$ be a state, $K, Q \in \mathbb{N}$, and $u \in \mathbb{Z}^2$ such that the ant's position repeats with period $Q$ and drift $u$ from time $K$ onward: $\forall j \in \mathbb{N},\; (\mathrm{run}_{K + j + Q}(\sigma)).\mathrm{pos} = (\mathrm{run}_{K + j}(\sigma)).\mathrm{pos} + u$. Then for all $m, j \in \mathbb{N}$:
--
--   $$(\mathrm{run}_{K + j + Qm}(\sigma)).\mathrm{pos} = (\mathrm{run}_{K + j}(\sigma)).\mathrm{pos} + m \cdot u.$$
--
--   This parametrizes every late-time position along a highway as a residue-class cell shifted by an integer multiple of the drift vector.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.period_iter` in `LangtonsAnt.Reduce` (lines 109–119).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Reduce.lean#L109-L119

import Definitions.hex_6f.hex_38.Def_LangtonsAnt_Reduce
open LangtonsAnt

theorem LangtonsAnt.period_iter {σ : State} {K Q : Nat} {u : Cell}
    (h : ∀ j, (run (K + j + Q) σ).pos = (run (K + j) σ).pos + u) :
    ∀ (m j : Nat), (run (K + j + Q * m) σ).pos = (run (K + j) σ).pos + Cell.nsmul m u := by sorry

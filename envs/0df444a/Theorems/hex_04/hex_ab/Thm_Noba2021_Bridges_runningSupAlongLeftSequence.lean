-- Prove2me | Theorems.hex_04.hex_ab.Thm_Noba2021_Bridges_runningSupAlongLeftSequence
-- name    : Noba2021.Bridges.runningSupAlongLeftSequence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:03:30.590569+00:00
-- url     : https://prove2.me/theorems/04ab7440-a61b-5b35-a861-1c551b5d1b28
-- title:
--   Running-supremum convergence along a left sequence
-- statement:
--   Use convergence of the terminal coordinate and eventual coverage of earlier coordinates.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.runningSupAlongLeftSequence (X : ℝ≥0 → ℝ) (s : ℝ≥0) (T : ℕ → ℝ≥0)
    (hT : ∀ n, T n ≤ s) (hlim : Tendsto T atTop (𝓝 s))
    (hX : Tendsto (fun n => X (T n)) atTop (𝓝 (X s)))
    (hb : BddAbove (X '' Icc 0 s)) :
    Tendsto (fun n => LevyExtrema.SBA.runSup X (T n)) atTop (𝓝 (LevyExtrema.SBA.runSup X s)) := by sorry

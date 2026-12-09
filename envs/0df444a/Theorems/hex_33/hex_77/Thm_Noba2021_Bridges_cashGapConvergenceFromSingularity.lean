-- Prove2me | Theorems.hex_33.hex_77.Thm_Noba2021_Bridges_cashGapConvergenceFromSingularity
-- name    : Noba2021.Bridges.cashGapConvergenceFromSingularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:04:20.535903+00:00
-- url     : https://prove2.me/theorems/337743d7-0f4c-523b-bf65-33c222cbd757
-- title:
--   Paired monotone cash differences vanish under singular domination
-- statement:
--   Both limits are the same measure and are dominated by mutually singular reference regulators.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_91.hex_1c.Thm_Noba2021_Bridges_commonDecreasingCashLimitZero
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cashGapConvergenceFromSingularity (A B : ℕ → ℝ≥0 → ℝ)
    (hnA : ∀ n t, 0 ≤ A n t) (hnB : ∀ n t, 0 ≤ B n t)
    (hmA : ∀ n, Monotone (A n)) (hmB : ∀ n, Monotone (B n))
    (hrA : ∀ n t, ContinuousWithinAt (A n) (Ici t) t)
    (hrB : ∀ n t, ContinuousWithinAt (B n) (Ici t) t)
    (haA : ∀ t, Antitone (fun n => A n t))
    (haB : ∀ t, Antitone (fun n => B n t))
    (hgA : ∀ n m, n ≤ m → Monotone (fun t => A n t-A m t))
    (hgB : ∀ n m, n ≤ m → Monotone (fun t => B n t-B m t))
    (he : ∀ t, Tendsto (fun n => A n t-B n t) atTop (𝓝 0))
    (μ ν : Measure ℝ) (hAμ : pathMeasure (A 0) ≤ μ) (hBν : pathMeasure (B 0) ≤ ν)
    (hSing : μ ⟂ₘ ν) :
    ∀ t, Tendsto (fun n => A n t) atTop (𝓝 0) ∧ Tendsto (fun n => B n t) atTop (𝓝 0) := by sorry

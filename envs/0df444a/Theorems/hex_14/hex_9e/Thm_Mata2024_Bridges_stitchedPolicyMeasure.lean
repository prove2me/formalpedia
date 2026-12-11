-- Prove2me | Theorems.hex_14.hex_9e.Thm_Mata2024_Bridges_stitchedPolicyMeasure
-- name    : Mata2024.Bridges.stitchedPolicyMeasure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:52:34.521563+00:00
-- url     : https://prove2.me/theorems/149e018d-001c-59f3-b649-35a929d02738
-- title:
--   Stitched Policy Measure
-- statement:
--   Stitched Policy Measure. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.stitchedPolicyMeasure (A : ℕ → StieltjesFunction ℝ) (hA : ∀ n t, t < 0 → A n t = 0)
    (τ : ℕ → ℝ) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (N : ℝ → ℕ)
    (hN : ∀ t ≥ 0, τ (N t) ≤ t ∧ t < τ (N t+1))
    (L : ℝ≥0 → ℝ) (hL : Monotone L) (hL₀ : 0 ≤ L 0) (hLc : ∀ t, ContinuousWithinAt L (Ici t) t)
    (hF : ∀ t : ℝ≥0, L t = (∑ n ∈ Finset.range (N t), leftLim (A n) (τ (n+1)-τ n)) +
      A (N t) (t-τ (N t))) :
    pathMeasure L = Measure.sum (fun n => ((A n).measure.restrict (Iio (τ (n+1)-τ n))).map (fun s => τ n+s)) := by sorry

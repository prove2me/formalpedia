-- Prove2me | Theorems.hex_19.hex_41.Thm_Noba2021_Bridges_strictCrossingAnchorFacts
-- name    : Noba2021.Bridges.strictCrossingAnchorFacts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:39:49.066045+00:00
-- url     : https://prove2.me/theorems/1941b04b-daf1-5da3-b9f9-139668d6fdab
-- title:
--   Strict right-continuous first crossing facts for one-sided reflection legs
-- statement:
--   Before the strict crossing there is no overshoot; before every strictly later horizon a positive overshoot has occurred. Right-continuity ensures the crossing level has been reached at the anchor itself.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.strictCrossingAnchorFacts (f : ℝ≥0 → ℝ) (b : ℝ)
    (hC : ∀ t, ContinuousWithinAt f (Ici t) t) :
    let τ := firstAbove (fun t (_ : Unit) => f t) b ()
    (∀ t : ℝ≥0, 0 < t → (t:WithTop ℝ≥0) < τ → f t ≤ b) ∧
    (∀ t : ℝ≥0, τ < (t:WithTop ℝ≥0) → ∃ s : ℝ≥0, 0 < s ∧ s < t ∧ b < f s) ∧
    (∀ t : ℝ≥0, τ = (t:WithTop ℝ≥0) → b ≤ f t) := by sorry

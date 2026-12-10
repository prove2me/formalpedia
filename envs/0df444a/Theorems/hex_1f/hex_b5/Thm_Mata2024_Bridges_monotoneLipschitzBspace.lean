-- Prove2me | Theorems.hex_1f.hex_b5.Thm_Mata2024_Bridges_monotoneLipschitzBspace
-- name    : Mata2024.Bridges.monotoneLipschitzBspace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:29:16.068808+00:00
-- url     : https://prove2.me/theorems/1fb5f079-7e3b-5a24-acc3-937c5d45877c
-- title:
--   Nonnegative-axis slope bounds imply continuity and linear growth
-- statement:
--   Nonnegative-axis slope bounds imply continuity and linear growth. This uses the exact regime-switching model, including allowed zero-width regimes.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.monotoneLipschitzBspace {E : Type} (f : ℝ → E → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ i x y, 0 ≤ x → x ≤ y → 0 ≤ f y i-f x i ∧ f y i-f x i ≤ K*(y-x)) :
    Bspace f := by sorry

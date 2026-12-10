-- Prove2me | Theorems.hex_06.hex_09.Thm_Mata2024_Bridges_rightSlopeRightContinuous
-- name    : Mata2024.Bridges.rightSlopeRightContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:15:51.965481+00:00
-- url     : https://prove2.me/theorems/0609530e-506f-5a41-9d3a-635e59600aad
-- title:
--   Right continuity of the right slope of a concave payoff
-- statement:
--   Each right secant bounds the limiting right slope from below and concavity gives the reverse bound.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rightSlopeRightContinuous (f : ℝ → ℝ) (β : ℝ) (hf : ContinuousOn f (Ici 0))
    (hC : ConcaveOn ℝ (Ici 0) f)
    (hB : ∀ x ≥ 0, ∀ y ≥ x, 0 ≤ f y-f x ∧ f y-f x ≤ β*(y-x)) :
    ∀ x ≥ 0, ContinuousWithinAt (rightSlope f) (Ici x) x := by sorry

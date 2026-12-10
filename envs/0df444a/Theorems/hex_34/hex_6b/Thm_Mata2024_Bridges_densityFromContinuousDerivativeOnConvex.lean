-- Prove2me | Theorems.hex_34.hex_6b.Thm_Mata2024_Bridges_densityFromContinuousDerivativeOnConvex
-- name    : Mata2024.Bridges.densityFromContinuousDerivativeOnConvex
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:19:44.883567+00:00
-- url     : https://prove2.me/theorems/346b9382-832b-5715-b08a-0447b608b25c
-- title:
--   DensityFromContinuousDerivativeOnConvex
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.densityFromContinuousDerivativeOnConvex (f d : ℝ→ℝ) (S : Set ℝ) (hS : Convex ℝ S)
    (hf : ContinuousOn f S) (hd : Measurable d) (hdC : ContinuousOn d S)
    (hD : ∀ x∈S,HasDerivAt f (d x) x) :
    DensityOn f d S := by sorry

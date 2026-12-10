-- Prove2me | Theorems.hex_47.hex_b7.Thm_Mata2024_Bridges_lintegralProductForgetMark
-- name    : Mata2024.Bridges.lintegralProductForgetMark
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:33:15.789923+00:00
-- url     : https://prove2.me/theorems/47b7c2bc-b8d8-5345-ac81-a4d19a9f84d6
-- title:
--   Lintegral Product Forget Mark
-- statement:
--   Lintegral Product Forget Mark. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.lintegralProductForgetMark {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (κ : Measure C) [SFinite μ] [SFinite ν] [IsProbabilityMeasure κ]
    (c : ℝ≥0∞) (f : A×B → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : A×B×C,f (z.1,z.2.1) ∂(c • μ).prod (ν.prod κ)) =
      c*(∫⁻ z,f z ∂μ.prod ν) := by sorry

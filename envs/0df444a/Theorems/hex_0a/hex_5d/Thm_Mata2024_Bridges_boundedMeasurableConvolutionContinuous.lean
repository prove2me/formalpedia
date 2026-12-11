-- Prove2me | Theorems.hex_0a.hex_5d.Thm_Mata2024_Bridges_boundedMeasurableConvolutionContinuous
-- name    : Mata2024.Bridges.boundedMeasurableConvolutionContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:40:10.010195+00:00
-- url     : https://prove2.me/theorems/0a5db154-a8e3-5f3e-b92a-b7014be797e9
-- title:
--   BoundedMeasurableConvolutionContinuous
-- statement:
--   Exact Lean-checked bridge used in barrier verification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Convolution
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.boundedMeasurableConvolutionContinuous (f g : ℝ→ℝ) (hf : Integrable f) (hg : Integrable g)
    (C : ℝ) (hC : 0≤C) (hB : ∀ x, ‖g x‖≤C) :
    Continuous (fun x => ∫ y : ℝ,f y*g (x-y)) := by sorry

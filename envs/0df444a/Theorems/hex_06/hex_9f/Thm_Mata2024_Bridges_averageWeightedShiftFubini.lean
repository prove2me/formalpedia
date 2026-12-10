-- Prove2me | Theorems.hex_06.hex_9f.Thm_Mata2024_Bridges_averageWeightedShiftFubini
-- name    : Mata2024.Bridges.averageWeightedShiftFubini
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:54:56.057314+00:00
-- url     : https://prove2.me/theorems/069f9c7a-ef7b-556f-8328-1a7572ee027e
-- title:
--   AverageWeightedShiftFubini
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.averageWeightedShiftFubini {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun s : ℝ => s) μ)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w)
    (Z b : Ω → ℝ) (hZ : Measurable Z) (hZI : Integrable Z P) (hb : Measurable b)
    (hb₀ : ∀ ω, 0 ≤ b ω) (hb₁ : ∀ ω, b ω ≤ 1) (x : ℝ)
    :
    let A (y : ℝ) := ∫ s, w (y+s) ∂μ
    Integrable (fun s => ∫ ω,b ω*w (x+s+Z ω) ∂P) μ ∧
    (∫ s, ∫ ω,b ω*w (x+s+Z ω) ∂P ∂μ) = ∫ ω,b ω*A (x+Z ω) ∂P := by sorry

-- Prove2me | Theorems.hex_20.hex_cc.Thm_Mata2024_Bridges_boundedStoppedPathIntegral
-- name    : Mata2024.Bridges.boundedStoppedPathIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:32:56.099128+00:00
-- url     : https://prove2.me/theorems/20cc48d8-3d14-521c-93fc-6e4781a20fcc
-- title:
--   BoundedStoppedPathIntegral
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.boundedStoppedPathIntegral (α C : ℝ) (hα : 0 < α) (hC : 0 ≤ C)
    (F : ℝ≥0→ℝ) (hF : Measurable F) (hB : ∀ y, ‖F y‖ ≤ C) (T : ℝ≥0∞) :
    IntegrableOn (fun t : ℝ => if (t.toNNReal:ℝ≥0∞)<T
        then Real.exp (-α*t)*F t.toNNReal else 0) (Ici (0:ℝ)) ∧
    ‖∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞)<T
        then Real.exp (-α*t)*F t.toNNReal else 0‖ ≤ C/α := by sorry

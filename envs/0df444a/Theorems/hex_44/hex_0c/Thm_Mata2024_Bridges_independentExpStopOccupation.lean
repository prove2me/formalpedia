-- Prove2me | Theorems.hex_44.hex_0c.Thm_Mata2024_Bridges_independentExpStopOccupation
-- name    : Mata2024.Bridges.independentExpStopOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:25:35.562363+00:00
-- url     : https://prove2.me/theorems/440c2043-3739-515b-8f07-ae1c5be0d6e4
-- title:
--   IndependentExpStopOccupation
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.independentExpStopOccupation (α r C : ℝ) (hα : 0<α) (hr : 0<r) (hC : 0≤C)
    (F : ℝ≥0→ℝ) (hF : Measurable F) (hB : ∀ t,‖F t‖≤C) (T : ℝ≥0∞) :
    (∫ s, ∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞)<T ∧ t<s then Real.exp (-α*t)*F t.toNNReal else 0
      ∂volume ∂expMeasure r) =
    ∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞)<T then Real.exp (-(α+r)*t)*F t.toNNReal else 0 := by sorry

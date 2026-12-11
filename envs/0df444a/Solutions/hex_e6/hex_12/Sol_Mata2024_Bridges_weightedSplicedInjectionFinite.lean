-- Prove2me | solution 1 for Mata2024.Bridges.weightedSplicedInjectionFinite
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:49:33.570871+00:00
-- url     : https://prove2.me/submissions/1fc385a0-6c89-4e46-b63c-15de83bb2d17

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false


theorem solution {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (w y : A→ℝ) (hw : Measurable w) (hy : Measurable y) (h0 : ∀ a,0 ≤ w a) (h1 : ∀ a,w a≤1)
    (hi : Integrable (fun a => w a*|y a|) μ)
    (R : A→ℝ≥0∞) (C : ℝ) (hR : ∀ a,R a ≤ ENNReal.ofReal (C+|y a|)) :
    (∫⁻ a,ENNReal.ofReal (w a)*R a ∂μ) < ⊤ := by
  have hb : ∀ a, ENNReal.ofReal (w a) * R a ≤ ENNReal.ofReal |C| + ENNReal.ofReal (w a * |y a|) := by
    intro a
    calc ENNReal.ofReal (w a) * R a ≤ ENNReal.ofReal (w a) * ENNReal.ofReal (C + |y a|) := by gcongr; exact hR a
    _ = ENNReal.ofReal (w a * (C+|y a|)) := (ENNReal.ofReal_mul (h0 a)).symm
    _ ≤ ENNReal.ofReal (|C| + w a * |y a|) := ENNReal.ofReal_le_ofReal (by nlinarith [h0 a, h1 a, le_abs_self C, neg_abs_le C, abs_nonneg (y a)])
    _ ≤ _ := ENNReal.ofReal_add_le
  refine lt_of_le_of_lt (lintegral_mono hb) ?_
  rw [lintegral_add_left measurable_const, lintegral_const]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _), hi.lintegral_lt_top⟩

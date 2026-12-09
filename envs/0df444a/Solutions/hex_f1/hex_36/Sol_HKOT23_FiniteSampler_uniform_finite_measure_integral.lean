-- Prove2me | solution 1 for HKOT23.FiniteSampler.uniform_finite_measure_integral
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:45:59.378089+00:00
-- url     : https://prove2.me/submissions/98e6336c-e3b1-4bf7-966f-d1652aa24bfb

import Mathlib

set_option autoImplicit false
set_option linter.all false

open MeasureTheory
open scoped ENNReal

theorem solution {J X E : Type*} [Fintype J] [Nonempty J] [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v : J → X)
    (F : X → E) :
    let μ := (Fintype.card J:ℝ≥0∞)⁻¹ • ∑ j : J, Measure.dirac (v j)
    IsProbabilityMeasure μ ∧ ∫ x, F x ∂μ = (Fintype.card J:ℝ)⁻¹ • ∑ j, F (v j) := by
  let c := Fintype.card J
  have hc : c ≠ 0 := (Fintype.card_pos (α := J)).ne'
  let ν : Measure X := ∑ j : J, Measure.dirac (v j)
  intro μ
  refine ⟨⟨?_⟩,?_⟩
  · have H : ν Set.univ = (c:ℝ≥0∞) := by
      simp [ν,c,Measure.finsetSum_apply]
    change (((c:ℝ≥0∞)⁻¹) • ν) Set.univ = 1
    rw [Measure.smul_apply,H]
    simpa [ENNReal.smul_def] using ENNReal.inv_mul_cancel (by exact_mod_cast hc) (by simp : (c:ℝ≥0∞) ≠ ∞)
  · change (∫ x, F x ∂((c:ℝ≥0∞)⁻¹ • ν)) = _
    rw [integral_smul_measure]
    simp only [ν, ENNReal.toReal_inv, ENNReal.toReal_natCast, integral_finsetSum_measure
      (fun j _ => integrable_dirac (a := v j) (by simp : ‖F (v j)‖ₑ < ∞)), integral_dirac]
    rfl

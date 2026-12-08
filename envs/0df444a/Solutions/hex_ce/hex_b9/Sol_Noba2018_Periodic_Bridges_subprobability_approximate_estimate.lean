-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.subprobability_approximate_estimate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:37:28.421617+00:00
-- url     : https://prove2.me/submissions/b41f2918-55df-4c93-94fe-160d30f732ad

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hm : μ univ ≤ 1) (f H : Ω → ℝ) (f₀ ε C : ℝ)
    (hf : Measurable f) (hH : Integrable H μ) (hε : 0 ≤ ε)
    (hbound : ∀ᵐ w ∂μ, |f w-f₀| ≤ ε+C*H w) :
    Integrable f μ ∧
    |(∫ w, f w ∂μ)-f₀| ≤ ε+C*(∫ w, H w ∂μ)+|f₀| * |μ.real univ-1| := by
  letI : IsFiniteMeasure μ := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  have hD : Integrable (fun w => f w-f₀) μ := by
    refine ((integrable_const ε).add (hH.const_mul C)).mono'
      (hf.sub measurable_const).aestronglyMeasurable ?_
    filter_upwards [hbound] with w hw
    simpa only [Real.norm_eq_abs, Pi.add_apply] using hw
  have hF : Integrable f μ := by
    simpa only [Pi.add_def, sub_add_cancel] using hD.add (integrable_const f₀)
  refine ⟨hF, ?_⟩
  have hReal : μ.real univ ≤ 1 := by
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hm)
  have hf₀ : (∫ _ : Ω, f₀ ∂μ) = μ.real univ * f₀ := by
    simp only [integral_const, smul_eq_mul]
  have hInt : |∫ w, (f w-f₀) ∂μ| ≤ ε+C*(∫ w, H w ∂μ) := by
    have H₁ : |∫ w, (f w-f₀) ∂μ| ≤ ∫ w, |f w-f₀| ∂μ := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := μ) (fun w => f w-f₀))
    have hJ : Integrable (fun w => ε+C*H w) μ := (integrable_const ε).add (hH.const_mul C)
    have H₂ := integral_mono_ae hD.abs hJ hbound
    rw [integral_add (integrable_const ε) (hH.const_mul C), integral_const, smul_eq_mul, integral_const_mul] at H₂
    exact H₁.trans (H₂.trans (add_le_add ((mul_le_mul_of_nonneg_right hReal hε).trans_eq (one_mul ε)) le_rfl))
  have hE : (∫ w, f w ∂μ)-f₀ =
      (∫ w, (f w-f₀) ∂μ) + (μ.real univ-1)*f₀ := by
    rw [integral_sub hF (integrable_const f₀), hf₀]
    ring
  rw [hE]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, mul_comm |μ.real univ-1| |f₀|]
  exact add_le_add hInt le_rfl

-- Prove2me | solution 1 for MemOracleLB.Optimization.T33.second_moment_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:12:05.770219+00:00
-- url     : https://prove2.me/submissions/7828dd9d-0cb8-42ed-a074-08c3590b12e4

import Mathlib
import Definitions.hex_12.hex_f7.Def_MemOracleLB_Optimization_Probability
import Theorems.hex_69.hex_e0.Thm_DonskerVaradhan_integral_sub_klDiv_le_log_integral_exp

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.T33SM
open MemOracleLB.Optimization

lemma map_inner_stdGaussian {d : ℕ} (u : E d) (hu : ‖u‖ = 1) :
    (stdGaussian (E d)).map (fun x => ⟪u, x⟫) = gaussianReal 0 1 := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (E d)) (innerSL ℝ u)
  have hf : (⇑(innerSL ℝ u) : E d → ℝ) = fun x => ⟪u, x⟫ := by
    funext x; simp [innerSL_apply_apply]
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hu] at h
  rw [hf] at h
  rw [h]; simp

lemma pdf_mul_exp (t : ℝ) :
    gaussianPDFReal 0 1 t * exp (t ^ 2 / 4) = (√(2 * π))⁻¹ * exp (-(1 / 4) * t ^ 2) := by
  rw [gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← exp_add]
  congr 2; ring

lemma integrable_exp_sq_gaussianReal :
    Integrable (fun t : ℝ => exp (t ^ 2 / 4)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianPDF_def,
    integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), pdf_mul_exp]
  exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _

lemma integral_exp_sq_gaussianReal :
    ∫ t, exp (t ^ 2 / 4) ∂(gaussianReal 0 1) = √2 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, pdf_mul_exp]
  rw [integral_const_mul, integral_gaussian]
  have h2 : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
  have h4 : √(π / (1 / 4)) = 2 * √π := by
    rw [show π / (1 / 4) = 2 ^ 2 * π by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hq : 0 < √2 := by positivity
  rw [h2, h4]
  field_simp
  linarith

end MemOracleLB.Optimization.T33SM

open MemOracleLB.Optimization MemOracleLB.Optimization.T33SM in
theorem solution {d : ℕ} (μ : Measure (E d)) [IsProbabilityMeasure μ]
    (hK : gaussianEntropy μ ≠ ⊤) (h2 : SecondMomentFinite μ) (u : E d) (hu : ‖u‖ = 1) :
    ∫ x, ⟪u, x⟫ ^ 2 ∂μ ≤ 4 * (gaussianEntropy μ).toReal + 2 * Real.log 2 := by
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.1 hK
  have hmap := map_inner_stdGaussian u hu
  have hmeas : Measurable (fun x : E d => ⟪u, x⟫) := by fun_prop
  have hexp : Integrable (fun x : E d => exp (⟪u, x⟫ ^ 2 / 4)) (stdGaussian (E d)) := by
    have h := integrable_exp_sq_gaussianReal
    rw [← hmap] at h
    exact (integrable_map_measure (by fun_prop) hmeas.aemeasurable).1 h
  have hint2 : Integrable (fun x : E d => ⟪u, x⟫ ^ 2) μ := by
    refine Integrable.mono' h2 (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := abs_real_inner_le_norm u x
    rw [hu, one_mul] at this
    nlinarith [abs_nonneg ⟪u, x⟫, sq_abs ⟪u, x⟫, norm_nonneg x]
  have hDV := DonskerVaradhan.integral_sub_klDiv_le_log_integral_exp (μ := stdGaussian (E d))
    (f := fun x => ⟪u, x⟫ ^ 2 / 4) (Q := μ) hac hexp (hint2.div_const 4) hllr
  have hI : ∫ x, exp (⟪u, x⟫ ^ 2 / 4) ∂(stdGaussian (E d)) = √2 := by
    rw [← integral_exp_sq_gaussianReal, ← hmap,
      integral_map hmeas.aemeasurable (by fun_prop)]
  rw [hI, integral_div] at hDV
  have hlog : Real.log √2 = Real.log 2 / 2 := by
    rw [Real.log_sqrt (by norm_num)]
  rw [hlog] at hDV
  unfold gaussianEntropy
  linarith

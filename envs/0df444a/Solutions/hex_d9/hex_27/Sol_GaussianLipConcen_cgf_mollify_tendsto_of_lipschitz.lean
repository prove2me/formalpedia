-- Prove2me | solution 1 for GaussianLipConcen.cgf_mollify_tendsto_of_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:00:12.808151+00:00
-- url     : https://prove2.me/submissions/58e72da7-7b39-4d12-a95a-c2ad4d20e694

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_8d.hex_fa.Thm_GaussianLipConcen_exp_linear_growth_integrable
import Theorems.hex_81.hex_5e.Thm_GaussianLipConcen_centered_mgf_mollify_tendsto_of_lipschitz
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.logExtendedReal_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
open Filter Topology
open scoped NNReal Topology
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GaussianLipConcen
theorem _root_.solution {f : 𝔼 → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (t : ℝ) :
    Tendsto (fun ε => cgf (fun x => mollify ε f x -
        ∫ y, mollify ε f y ∂(stdGaussianE n))
        (stdGaussianE n) t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (cgf (fun x => f x - ∫ y, f y ∂(stdGaussianE n))
        (stdGaussianE n) t)) := by
  let μ := stdGaussianE n
  simp only [cgf, mgf]
  have h_mgf_conv := centered_mgf_mollify_tendsto_of_lipschitz (n := n) hf t
  haveI : IsProbabilityMeasure μ := stdGaussianE_isProbabilityMeasure
  have h_centered_int : Integrable (fun x => exp (t * (f x - ∫ y, f y ∂μ))) μ := by
    have h_eq : ∀ x, exp (t * (f x - ∫ y, f y ∂μ)) =
        exp (-t * ∫ y, f y ∂μ) * exp (t * f x) := by
      intro x
      have h : t * (f x - ∫ y, f y ∂μ) = -t * ∫ y, f y ∂μ + t * f x := by ring
      rw [h, exp_add]
    simp_rw [h_eq]
    apply Integrable.const_mul
    apply Integrable.mono' (exp_linear_growth_integrable (f := f) (L := L) t)
    · apply Continuous.aestronglyMeasurable
      exact continuous_exp.comp (continuous_const.mul hf.continuous)
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (exp_pos _).le]
      have hL_pos : (0 : ℝ) ≤ L := L.coe_nonneg
      have h_bd : |f x| ≤ |f 0| + L * ‖x‖ := by
        have h_lip := hf.dist_le_mul x 0
        simp only [dist_zero_right, Real.dist_eq] at h_lip
        calc |f x| = |f x - f 0 + f 0| := by ring_nf
          _ ≤ |f x - f 0| + |f 0| := abs_add_le _ _
          _ ≤ L * ‖x‖ + |f 0| := by linarith
          _ = |f 0| + L * ‖x‖ := by ring
      calc exp (t * f x)
          ≤ exp (|t| * |f x|) := by
            apply exp_le_exp.mpr
            calc t * f x ≤ |t * f x| := le_abs_self _
              _ = |t| * |f x| := abs_mul t (f x)
        _ ≤ exp (|t| * (|f 0| + L * ‖x‖)) := by
            apply exp_le_exp.mpr
            apply mul_le_mul_of_nonneg_left h_bd (abs_nonneg _)
        _ ≤ exp (|t| * (|f 0| + L * Real.sqrt n + L * ‖x‖)) := by
            apply exp_le_exp.mpr
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            linarith [mul_nonneg hL_pos (Real.sqrt_nonneg n)]
  have h_target_pos : 0 < ∫ x, exp (t * (f x - ∫ y, f y ∂μ)) ∂μ := by
    apply integral_exp_pos h_centered_int
  have h_target_ne : (∫ x, exp (t * (f x - ∫ y, f y ∂μ)) ∂μ) ≠ 0 := ne_of_gt h_target_pos
  simp only [μ] at h_mgf_conv h_target_ne ⊢
  exact (Real.continuousAt_log h_target_ne).tendsto.comp h_mgf_conv
end GaussianLipConcen

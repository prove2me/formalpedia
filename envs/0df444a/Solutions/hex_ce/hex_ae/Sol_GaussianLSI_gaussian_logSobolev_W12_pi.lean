-- Prove2me | solution 1 for GaussianLSI.gaussian_logSobolev_W12_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:58:19.417473+00:00
-- url     : https://prove2.me/submissions/6c5fda53-6529-4983-bc76-566a37b10d7a

import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Theorems.hex_40.hex_0e.Thm_GaussianLSI_sum_expected_condEnt_le_grad_norm
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
import Theorems.hex_10.hex_37.Thm_SubAddEnt_entropy_subadditive
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.logExtendedReal_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators ENNReal
open GaussianLSI
namespace GaussianLSI
theorem _root_.solution {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : MemW12GaussianPi n g (GaussianMeasure.stdGaussianPi n))
    (hg_diff : Differentiable ℝ g)
    (hg_grad_cont : ∀ i, Continuous (fun x => partialDeriv i g x))
    (hg_log_int :
      Integrable (fun x => (g x)^2 * log ((g x)^2)) (GaussianMeasure.stdGaussianPi n)) :
    LogSobolev.entropy (GaussianMeasure.stdGaussianPi n) (fun x => (g x)^2) ≤
      2 * ∫ x, gradNormSq n g x ∂(GaussianMeasure.stdGaussianPi n) := by
  have hf_meas : Measurable (fun x => (g x)^2) :=
    hg_diff.continuous.measurable.pow_const 2
  have hf_nn : 0 ≤ᵐ[GaussianMeasure.stdGaussianPi n] (fun x => (g x)^2) :=
    Eventually.of_forall (fun x => sq_nonneg (g x))
  have hf_int : Integrable (fun x => (g x)^2) (GaussianMeasure.stdGaussianPi n) :=
    (hg.1).integrable_sq
  have h_subadd :=
    SubAddEnt.entropy_subadditive (μs := fun _ : Fin n => gaussianReal 0 1)
      (f := fun x => (g x)^2) hf_meas hf_nn hf_int (by
        simpa [GaussianMeasure.stdGaussianPi] using hg_log_int)
  have h_bound :=
    sum_expected_condEnt_le_grad_norm n g hg hg_diff hg_grad_cont hg_log_int
  calc
    LogSobolev.entropy (GaussianMeasure.stdGaussianPi n) (fun x => (g x)^2)
        ≤ ∑ i : Fin n,
            ∫ x, SubAddEnt.condEntExceptCoord (μs := fun _ : Fin n => gaussianReal 0 1) i
              (fun z => (g z)^2) x ∂(GaussianMeasure.stdGaussianPi n) := by
          simpa [GaussianMeasure.stdGaussianPi] using h_subadd
    _ ≤ 2 * ∫ x, gradNormSq n g x ∂(GaussianMeasure.stdGaussianPi n) := h_bound
end GaussianLSI

-- Prove2me | solution 1 for GaussianLSI.condEnt_sq_le_partial_deriv_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:54:18.018488+00:00
-- url     : https://prove2.me/submissions/39ae5923-04fd-40ac-b8fd-7cf1e3191490

import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Theorems.hex_5e.hex_98.Thm_GaussianLSI_sliceFunction_differentiable
import Theorems.hex_17.hex_71.Thm_GaussianLSI_deriv_sliceFunction_eq_partialDeriv
import Theorems.hex_70.hex_24.Thm_GaussianLSI_slice_fderiv_continuous
import Theorems.hex_82.hex_44.Thm_GaussianLSI_condEntExceptCoord_sq_eq_slice_entropy
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_07.hex_13.Thm_GaussianSobolevReal_gaussian_logSobolev_W12_real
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
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators ENNReal
open GaussianLSI
namespace GaussianLSI
theorem _root_.solution {n : ℕ} (i : Fin n) (g : (Fin n → ℝ) → ℝ)
    (hg_diff : Differentiable ℝ g)
    (hg_grad_cont : ∀ i, Continuous (fun x => partialDeriv i g x))
    (x : Fin n → ℝ)
    (hslice : GaussianSobolevReal.MemW12GaussianReal (sliceFunction i g x) (gaussianReal 0 1)) :
    SubAddEnt.condEntExceptCoord (μs := fun _ : Fin n => gaussianReal 0 1) i
        (fun z => (g z)^2) x ≤
      2 * ∫ y, (partialDeriv i g (Function.update x i y))^2 ∂(gaussianReal 0 1) := by
  have h_diff : Differentiable ℝ (sliceFunction i g x) :=
    sliceFunction_differentiable i g hg_diff x
  have h_grad_cont : Continuous (fun y => fderiv ℝ (sliceFunction i g x) y) :=
    slice_fderiv_continuous i g hg_diff hg_grad_cont x
  have h_lsi :=
    GaussianSobolevReal.gaussian_logSobolev_W12_real
      (f := sliceFunction i g x) hslice h_diff h_grad_cont
  have h_lsi' :
      LogSobolev.entropy (gaussianReal 0 1) (fun y => (sliceFunction i g x y)^2) ≤
        2 * ∫ y, ‖fderiv ℝ (sliceFunction i g x) y‖^2 ∂(gaussianReal 0 1) := by
    simpa [GaussianPoincare.stdGaussianMeasure, GaussianPoincare.stdGaussian] using h_lsi
  have h_ent_eq := condEntExceptCoord_sq_eq_slice_entropy (i := i) (g := g) (x := x)
  have h_lsi'' :
      SubAddEnt.condEntExceptCoord (μs := fun _ : Fin n => gaussianReal 0 1) i
          (fun z => (g z)^2) x ≤
        2 * ∫ y, ‖fderiv ℝ (sliceFunction i g x) y‖^2 ∂(gaussianReal 0 1) := by
    simpa [h_ent_eq] using h_lsi'
  have h_integral_eq :
      ∫ y, ‖fderiv ℝ (sliceFunction i g x) y‖^2 ∂(gaussianReal 0 1) =
        ∫ y, (partialDeriv i g (Function.update x i y))^2 ∂(gaussianReal 0 1) := by
    apply integral_congr_ae
    refine Eventually.of_forall ?_
    intro y
    have h_norm : ‖fderiv ℝ (sliceFunction i g x) y‖ =
        ‖deriv (sliceFunction i g x) y‖ := by
      simpa using
        (norm_deriv_eq_norm_fderiv (f := sliceFunction i g x) (x := y)).symm
    calc
      ‖fderiv ℝ (sliceFunction i g x) y‖^2
          = ‖deriv (sliceFunction i g x) y‖^2 := by
              simp [h_norm]
      _ = (partialDeriv i g (Function.update x i y))^2 := by
          simp [deriv_sliceFunction_eq_partialDeriv (i := i) (g := g) hg_diff x y,
            Real.norm_eq_abs, sq_abs]
  calc
    SubAddEnt.condEntExceptCoord (μs := fun _ : Fin n => gaussianReal 0 1) i
        (fun z => (g z)^2) x
        ≤ 2 * ∫ y, ‖fderiv ℝ (sliceFunction i g x) y‖^2 ∂(gaussianReal 0 1) := h_lsi''
    _ = 2 * ∫ y, (partialDeriv i g (Function.update x i y))^2 ∂(gaussianReal 0 1) := by
        simp [h_integral_eq]
end GaussianLSI

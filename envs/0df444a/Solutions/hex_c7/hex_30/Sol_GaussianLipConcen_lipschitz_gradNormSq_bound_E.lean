-- Prove2me | solution 1 for GaussianLipConcen.lipschitz_gradNormSq_bound_E
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:53:14.991058+00:00
-- url     : https://prove2.me/submissions/76496ef9-1b30-4453-be50-9ddf76ab86e0

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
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
namespace GaussianLipConcen
theorem _root_.solution {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : LipschitzWith (Real.toNNReal L) f)
    (hf_C1 : ContDiff ℝ 1 f) (x : EuclideanSpace ℝ (Fin n)) :
    GaussianLSI.gradNormSq n (f ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm)
      ((EuclideanSpace.equiv (Fin n) ℝ) x) ≤ L^2 := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let f' := f ∘ e.symm
  have h_fderiv_bound : ‖fderiv ℝ f x‖ ≤ L := by
    have := norm_fderiv_le_of_lipschitz ℝ hf_lip (x₀ := x)
    simp only [Real.coe_toNNReal L hL] at this
    exact this
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h_sum_sq : ∑ i, (fderiv ℝ f x (b i))^2 = ‖fderiv ℝ f x‖^2 := by
    haveI : CompleteSpace (EuclideanSpace ℝ (Fin n)) := inferInstance
    let Lf := fderiv ℝ f x
    let a : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm Lf
    have ha : ∀ v, Lf v = @inner ℝ _ _ a v := fun v => InnerProductSpace.toDual_symm_apply.symm
    have h_parseval := b.sum_sq_norm_inner_right a
    have h_parseval' : ∑ i, (@inner ℝ _ _ a (b i))^2 = ‖a‖^2 := by
      convert h_parseval using 2 with i
      rw [real_inner_comm, Real.norm_eq_abs, ← sq_abs]
    have h_norm : ‖a‖ = ‖Lf‖ := by simp only [a, LinearIsometryEquiv.norm_map]
    calc ∑ i, (Lf (b i))^2 = ∑ i, (@inner ℝ _ _ a (b i))^2 := by simp [ha]
      _ = ‖a‖^2 := h_parseval'
      _ = ‖Lf‖^2 := by rw [h_norm]
  -- ∂ᵢf'(e x) = fderiv f x (b i)
  have h_partial_eq : ∀ i, GaussianLSI.partialDeriv i f' (e x) = fderiv ℝ f x (b i) := by
    intro i
    simp only [GaussianLSI.partialDeriv, f']
    have hf_diff : DifferentiableAt ℝ f x := hf_C1.differentiable (by norm_num) x
    have he_diff : DifferentiableAt ℝ e.symm (e x) := e.symm.differentiable.differentiableAt
    have hf_diff' : DifferentiableAt ℝ f (e.symm (e x)) := by
      simp only [ContinuousLinearEquiv.symm_apply_apply]
      exact hf_diff
    have h_fderiv_esymm : fderiv ℝ (↑e.symm) (e x) = (e.symm : (Fin n → ℝ) →L[ℝ] _) :=
      ContinuousLinearEquiv.fderiv e.symm
    have h_fderiv_comp : fderiv ℝ (f ∘ e.symm) (e x) = (fderiv ℝ f x).comp (e.symm : (Fin n → ℝ) →L[ℝ] _) := by
      have := fderiv_comp (e x) hf_diff' he_diff
      rw [this, h_fderiv_esymm]
      congr 1
    rw [h_fderiv_comp]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    congr 1
    rw [EuclideanSpace.basisFun_apply]
    rfl
  unfold GaussianLSI.gradNormSq
  calc ∑ i : Fin n, (GaussianLSI.partialDeriv i f' (e x))^2
      = ∑ i, (fderiv ℝ f x (b i))^2 := by simp [h_partial_eq]
    _ = ‖fderiv ℝ f x‖^2 := h_sum_sq
    _ ≤ L^2 := sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ f x)]) h_fderiv_bound
end GaussianLipConcen

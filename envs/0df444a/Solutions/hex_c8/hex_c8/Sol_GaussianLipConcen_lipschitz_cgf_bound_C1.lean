-- Prove2me | solution 1 for GaussianLipConcen.lipschitz_cgf_bound_C1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:00:59.197154+00:00
-- url     : https://prove2.me/submissions/d41713f7-e925-4586-9223-97fa9541e720

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_32.hex_ac.Thm_GaussianLipConcen_cgf_bound
import Theorems.hex_c7.hex_30.Thm_GaussianLipConcen_lipschitz_gradNormSq_bound_E
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_4e.hex_8b.Thm_GaussianMeasure_integral_stdGaussianE_eq
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_29.hex_f0.Thm_LipschitzConcentration_lipschitz_integrable_stdGaussianPi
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
theorem _root_.solution {f : 𝔼 → ℝ} {L : ℝ}
    (hn : 0 < n) (hL : 0 < L)
    (hf_lip : LipschitzWith (Real.toNNReal L) f)
    (hf_C1 : ContDiff ℝ 1 f) (t : ℝ) :
    let μ := stdGaussianE n
    cgf (fun x => f x - ∫ y, f y ∂μ) μ t ≤ t^2 * L^2 / 2 := by
  let μ := stdGaussianE n
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let f' := f ∘ e.symm
  let μ' := stdGaussianPi n
  have h_int_eq : ∫ y, f y ∂μ = ∫ w, f' w ∂μ' := by
    rw [integral_stdGaussianE_eq]; rfl
  have hf'_C1 : ContDiff ℝ 1 f' := hf_C1.comp e.symm.contDiff
  have hf'_lip : LipschitzWith (Real.toNNReal (Real.sqrt n * L)) f' := by
    have he_lip : LipschitzWith (Real.toNNReal (Real.sqrt n)) e.symm := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro w₁ w₂
      rw [Real.coe_toNNReal _ (Real.sqrt_nonneg n)]
      have h_norm : ∀ v : Fin n → ℝ, ‖e.symm v‖ ≤ Real.sqrt n * ‖v‖ := by
        intro v
        rw [EuclideanSpace.norm_eq]
        have h_sum : ∑ i, ‖v i‖^2 ≤ n * ‖v‖^2 := by
          have h_each : ∀ i, ‖v i‖^2 ≤ ‖v‖^2 := fun i => by
            have := norm_le_pi_norm v i
            exact sq_le_sq' (by linarith [norm_nonneg (v i)]) this
          calc ∑ i, ‖v i‖^2 ≤ ∑ _ : Fin n, ‖v‖^2 := sum_le_sum (fun i _ => h_each i)
            _ = n * ‖v‖^2 := by simp
        calc Real.sqrt (∑ i, ‖v i‖^2)
            ≤ Real.sqrt (n * ‖v‖^2) := Real.sqrt_le_sqrt h_sum
          _ = Real.sqrt n * Real.sqrt (‖v‖^2) := Real.sqrt_mul (Nat.cast_nonneg n) _
          _ = Real.sqrt n * |‖v‖| := by rw [Real.sqrt_sq_eq_abs]
          _ = Real.sqrt n * ‖v‖ := by rw [abs_of_nonneg (norm_nonneg _)]
      calc dist (e.symm w₁) (e.symm w₂) = ‖e.symm w₁ - e.symm w₂‖ := dist_eq_norm _ _
        _ = ‖e.symm (w₁ - w₂)‖ := by simp [map_sub]
        _ ≤ Real.sqrt n * ‖w₁ - w₂‖ := h_norm _
        _ = Real.sqrt n * dist w₁ w₂ := by rw [dist_eq_norm]
    have h := hf_lip.comp he_lip
    convert h using 2
    rw [mul_comm, Real.toNNReal_mul (le_of_lt hL)]
  have hf'_int : Integrable f' μ' :=
    LipschitzConcentration.lipschitz_integrable_stdGaussianPi f' (Real.sqrt n * L)
      (by positivity) hf'_lip
  have h_gradbound : ∀ w, GaussianLSI.gradNormSq n f' w ≤ L^2 := fun w =>
    lipschitz_gradNormSq_bound_E (le_of_lt hL) hf_lip hf_C1 (e.symm w)
  have h_cgf' : cgf (fun w => f' w - ∫ z, f' z ∂μ') μ' t ≤ t^2 * L^2 / 2 :=
    cgf_bound hL hf'_lip (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hL) hf'_C1 h_gradbound hf'_int t
  simp only [cgf, mgf]
  have h_eq : ∫ x, exp (t * (f x - ∫ y, f y ∂μ)) ∂μ =
              ∫ w, exp (t * (f' w - ∫ z, f' z ∂μ')) ∂μ' := by
    rw [h_int_eq]
    rw [integral_stdGaussianE_eq]
    simp only [f', e, μ', Function.comp_apply]
  rw [h_eq]
  exact h_cgf'
end GaussianLipConcen

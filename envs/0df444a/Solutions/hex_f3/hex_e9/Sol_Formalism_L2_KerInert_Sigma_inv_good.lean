-- Prove2me | solution 1 for Formalism.L2.KerInert.Sigma.inv_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:35:35.211258+00:00
-- url     : https://prove2.me/submissions/49d6ea79-9800-4b7b-9f47-5d04ccd3bd31

import Mathlib
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsSigma
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_c5.hex_c6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PowerSeriesEmbedding
import Definitions.hex_c3.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ExistsTorsionPointOfLattice
import Definitions.hex_a2.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_ExistsPeriodPairOfIsLat
import Definitions.hex_7b.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LamConjTheta0
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_10.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_IsogenyFormulaInstance
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_51.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_HomotheticLatticeIntegralOf
import Definitions.hex_31.hex_18.Def_Formalism_GaussJetBounds_GaussJetProofs_NormNatCastEqPowPadicValNat
import Definitions.hex_87.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PadicNormTwoHundredSixteenEqOneOfFiveLe
import Theorems.hex_5f.hex_7e.Thm_Formalism_L2_KerInert_Sigma_wp_sub_kur
import Theorems.hex_f7.hex_e9.Thm_Formalism_L2_KerInert_Sigma_nadd
import Theorems.hex_e0.hex_a4.Thm_Formalism_L2_KerInert_Sigma_nmul
import Theorems.hex_6d.hex_f4.Thm_Formalism_L2_KerInert_Sigma_nsub
import Theorems.hex_e3.hex_09.Thm_Formalism_L2_KerInert_Sigma_nofNat
import Theorems.hex_6f.hex_66.Thm_Formalism_L2_KerInert_Sigma_padic_norm_twelve_eq_one_of_five_le
import Theorems.hex_19.hex_ef.Thm_Formalism_L2_KerInert_Sigma_padicNorm_twoHundredSixteen_eq_one_of_five_le
import Theorems.hex_d5.hex_98.Thm_Formalism_L2_Th1_A_Q2_nadd
import Theorems.hex_6e.hex_14.Thm_Formalism_L2_Th1_A_Q2_nmul
import Theorems.hex_a7.hex_6c.Thm_Formalism_L2_Th1_A_Q2_nsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Sigma
open NumberField Formalism.BasicNotions
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.Sigma
theorem _root_.solution (W : WeierstrassCurve ℂ_[p]) (h5 : 5 ≤ p) (i1 : ‖W.a₁‖ ≤ 1) (i2 : ‖W.a₂‖ ≤ 1)
    (i3 : ‖W.a₃‖ ≤ 1) (i4 : ‖W.a₄‖ ≤ 1) (i6 : ‖W.a₆‖ ≤ 1) (hΔ : ‖W.Δ‖ = 1)
    (w1 : W.a₁ ∈ Formalism.MainNotions.GL3Theta.Wp p) (w2 : W.a₂ ∈ Formalism.MainNotions.GL3Theta.Wp p) (w3 : W.a₃ ∈ Formalism.MainNotions.GL3Theta.Wp p)
    (w4 : W.a₄ ∈ Formalism.MainNotions.GL3Theta.Wp p) (w6 : W.a₆ ∈ Formalism.MainNotions.GL3Theta.Wp p) :
    Formalism.L2.Th1.A.g₂ W ∈ Formalism.L2.Th1.CM.MaximalUnramifiedExtension p ∧ Formalism.L2.Th1.A.g₃ W ∈ Formalism.L2.Th1.CM.MaximalUnramifiedExtension p ∧
      ‖Formalism.L2.Th1.A.g₂ W‖ ≤ 1 ∧ ‖Formalism.L2.Th1.A.g₃ W‖ ≤ 1 ∧
      ‖Formalism.L2.Th1.A.g₂ W ^ 3 - 27 * Formalism.L2.Th1.A.g₃ W ^ 2‖ = 1 := by
  have k1 := wp_sub_kur _ w1
  have k2 := wp_sub_kur _ w2
  have k3 := wp_sub_kur _ w3
  have k4 := wp_sub_kur _ w4
  have k6 := wp_sub_kur _ w6
  have hb2 : W.b₂ ∈ Formalism.L2.Th1.CM.MaximalUnramifiedExtension p ∧ ‖W.b₂‖ ≤ 1 := by
    unfold WeierstrassCurve.b₂
    exact ⟨add_mem (pow_mem k1 2) (mul_mem (ofNat_mem _ 4) k2),
      nadd (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) i1) (nmul (nofNat 4) i2)⟩
  have hb4 : W.b₄ ∈ Formalism.L2.Th1.CM.MaximalUnramifiedExtension p ∧ ‖W.b₄‖ ≤ 1 := by
    unfold WeierstrassCurve.b₄
    exact ⟨add_mem (mul_mem (ofNat_mem _ 2) k4) (mul_mem k1 k3), nadd (nmul (nofNat 2) i4) (nmul i1 i3)⟩
  have hb6 : W.b₆ ∈ Formalism.L2.Th1.CM.MaximalUnramifiedExtension p ∧ ‖W.b₆‖ ≤ 1 := by
    unfold WeierstrassCurve.b₆
    exact ⟨add_mem (pow_mem k3 2) (mul_mem (ofNat_mem _ 4) k6),
      nadd (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) i3) (nmul (nofNat 4) i6)⟩
  obtain ⟨m2, n2⟩ := hb2
  obtain ⟨m4, n4⟩ := hb4
  obtain ⟨m6, n6⟩ := hb6
  have hc4 : W.c₄ ∈ Formalism.L2.Th1.CM.MaximalUnramifiedExtension p ∧ ‖W.c₄‖ ≤ 1 := by
    unfold WeierstrassCurve.c₄
    exact ⟨sub_mem (pow_mem m2 2) (mul_mem (ofNat_mem _ 24) m4),
      nsub (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) n2) (nmul (nofNat 24) n4)⟩
  have hc6 : W.c₆ ∈ Formalism.L2.Th1.CM.MaximalUnramifiedExtension p ∧ ‖W.c₆‖ ≤ 1 := by
    unfold WeierstrassCurve.c₆
    exact ⟨sub_mem (add_mem (neg_mem (pow_mem m2 3)) (mul_mem (mul_mem (ofNat_mem _ 36) m2) m4))
        (mul_mem (ofNat_mem _ 216) m6),
      nsub (nadd (by rw [norm_neg, norm_pow]; exact pow_le_one₀ (norm_nonneg _) n2)
        (nmul (nmul (nofNat 36) n2) n4)) (nmul (nofNat 216) n6)⟩
  have e12 := padic_norm_twelve_eq_one_of_five_le (p := p) h5
  have e216 := padicNorm_twoHundredSixteen_eq_one_of_five_le (p := p) h5
  have h12 : (12 : ℂ_[p]) ≠ 0 := by intro h; rw [h, norm_zero] at e12; exact zero_ne_one e12
  have h216 : (216 : ℂ_[p]) ≠ 0 := by intro h; rw [h, norm_zero] at e216; exact zero_ne_one e216
  refine ⟨div_mem hc4.1 (ofNat_mem _ 12), div_mem hc6.1 (ofNat_mem _ 216), ?_, ?_, ?_⟩
  · unfold Formalism.L2.Th1.A.g₂; rw [norm_div, e12, div_one]; exact hc4.2
  · unfold Formalism.L2.Th1.A.g₃; rw [norm_div, e216, div_one]; exact hc6.2
  · have hrel := W.c_relation
    have e : Formalism.L2.Th1.A.g₂ W ^ 3 - 27 * Formalism.L2.Th1.A.g₃ W ^ 2 = W.Δ := by
      unfold Formalism.L2.Th1.A.g₂ Formalism.L2.Th1.A.g₃
      have h1728 : (1728 : ℂ_[p]) = 12 ^ 3 := by norm_num
      field_simp
      linear_combination (-(216 : ℂ_[p]) ^ 2 * 12 ^ 3 / 1728 + 0) * hrel
    rw [e, hΔ]
end Formalism.L2.KerInert.Sigma

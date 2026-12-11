-- Prove2me | solution 1 for GlobalTheory.DenseGL.dense_two_sided
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:50:13.565171+00:00
-- url     : https://prove2.me/submissions/5032a94c-f246-49c1-a57b-307767a04040

import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_b5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NumberFieldGLDenseInCompletionGLTwoSided
import Theorems.hex_45.hex_27.Thm_GlobalTheory_DenseGL_approx
import Theorems.hex_c3.hex_a5.Thm_GlobalTheory_DenseGL_bound
import Theorems.hex_d8.hex_a0.Thm_GlobalTheory_DenseGL_one_add_small
import Theorems.hex_26.hex_8c.Thm_GlobalTheory_DenseGL_entry_le
import Theorems.hex_ec.hex_13.Thm_Formalism_G_LogP_hX1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_57.hex_41.Thm_GlobalTheory_TwU_KapLawLt_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_66.hex_27.Thm_PI_SplitIntLoc_Proof_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DenseGL
namespace GlobalTheory.DenseGL
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) (n N : ℕ) (A : GL (Fin n) (P.adicCompletion E)), ∃ γ : GL (Fin n) E, ∀ r s, Valued.v (((A⁻¹).1 * γ.1.map (algebraMap E (P.adicCompletion E)) - 1) r s) ≤ WithZero.exp (-(N : ℤ)) ∧ Valued.v (((γ⁻¹).1.map (algebraMap E (P.adicCompletion E)) * A.1 - 1) r s) ≤ WithZero.exp (-(N : ℤ)) := by
  intro E _ _ P n N A
  set f := algebraMap E (P.adicCompletion E)
  set B := (A⁻¹).1 with hBdef
  have hBA : B * A.1 = 1 := Units.inv_mul A
  obtain ⟨L, hL⟩ := bound P B
  choose C hC using fun r s => approx P (A.1 r s) ((N : ℤ) + 1 + L)
  let Cm : Matrix (Fin n) (Fin n) E := Matrix.of C
  set C' := Cm.map f with hC'
  set X := B * C' - 1 with hXdef
  have hXe : X = B * (C' - A.1) := by rw [Matrix.mul_sub, hBA]
  have hsmall : ∀ r s, Valued.v (X r s) ≤ WithZero.exp (-((N : ℤ) + 1)) := by
    intro r s
    rw [hXe]
    refine (entry_le B (C' - A.1) _ (WithZero.exp (-((N : ℤ) + 1 + L))) hL (fun k s => ?_) r s).trans (le_of_eq ?_)
    · show Valued.v (f (C k s) - A.1 k s) ≤ _
      rw [Valuation.map_sub_swap]
      exact hC k s
    · rw [← WithZero.exp_add]; congr 1; ring
  have hN1 : WithZero.exp (-((N : ℤ) + 1)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hNN : WithZero.exp (-((N : ℤ) + 1)) ≤ WithZero.exp (-(N : ℤ)) := by
    rw [WithZero.exp_le_exp]; omega
  have hX1 : ∀ r s, Valued.v (X r s) < 1 := fun r s => (hsmall r s).trans_lt hN1
  obtain ⟨hdet, hint⟩ := one_add_small P X hX1
  have hY : 1 + X = B * C' := by rw [hXdef]; abel
  have hCdet : Cm.det ≠ 0 := by
    intro h0
    have : (1 + X).det = 0 := by
      rw [hY, Matrix.det_mul, hC', ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero,
        mul_zero]
    rw [this, map_zero] at hdet
    exact zero_ne_one hdet
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero Cm hCdet, fun r s => ⟨?_, ?_⟩⟩
  · exact (hsmall r s).trans hNN
  · set γ := Matrix.GeneralLinearGroup.mkOfDetNeZero Cm hCdet
    have hγ : γ.1 = Cm := rfl
    set D := (γ⁻¹).1.map f
    have hCD : C' * D = 1 := by
      rw [hC', ← hγ, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero f) (map_one f)]
    have hYZ : (1 + X) * (D * A.1) = 1 := by
      rw [hY, Matrix.mul_assoc, ← Matrix.mul_assoc C', hCD, Matrix.one_mul, hBA]
    have hZ : D * A.1 = (1 + X)⁻¹ := (Matrix.inv_eq_right_inv hYZ).symm
    have hZY : (D * A.1) * (1 + X) = 1 := by
      rw [hZ]; exact Matrix.nonsing_inv_mul _ (by
        refine isUnit_iff_ne_zero.2 fun h => ?_; rw [h, map_zero] at hdet; exact zero_ne_one hdet)
    have hdiff : D * A.1 - 1 = -((D * A.1) * X) := by
      rw [Matrix.mul_add, Matrix.mul_one] at hZY
      rw [← hZY]; abel
    rw [hdiff, Matrix.neg_apply, Valuation.map_neg]
    refine (entry_le _ X 1 _ (by rw [hZ]; exact hint) hsmall r s).trans ?_
    rw [one_mul]; exact hNN
end GlobalTheory.DenseGL

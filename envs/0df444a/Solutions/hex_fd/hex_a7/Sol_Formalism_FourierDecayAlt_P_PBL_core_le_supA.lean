-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.core_le_supA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:53:43.947884+00:00
-- url     : https://prove2.me/submissions/dc61bb51-ad47-4b06-9dc5-dbbd0b83e9f7

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_21.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelOneWordEstimate
import Definitions.hex_bb.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramProductIdentities
import Definitions.hex_f5.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealWeightedForms
import Definitions.hex_de.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupremumAIsMajorant
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Definitions.hex_64.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleAtOfAdmissibleList
import Definitions.hex_23.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCutInside
import Definitions.hex_e0.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutIntervalLong
import Theorems.hex_53.hex_0c.Thm_P2M_Formalism_FourierDecayAlt_P_PBL_ntop_eq_N__9934c2b8d9c4
import Theorems.hex_66.hex_31.Thm_Formalism_FourierDecayAlt_P_PBL_cutI_eq
import Theorems.hex_41.hex_9c.Thm_Formalism_FourierDecayAlt_P_PBL_core_bdd
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_69.hex_eb.Thm_Formalism_FourierDecayAlt_P_Fr5_core
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_3e.hex_ba.Thm_Formalism_FourierDecayAlt_P_Jx5_sup_core
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_ef.hex_91.Thm_Formalism_FourierDecayAlt_P_ScalarCastIdentities_core
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
import Theorems.hex_bd.hex_c4.Thm_P2M_Formalism_FourierDecayAlt_P_Jx5_rd_pos__157dd2cb063d
import Theorems.hex_64.hex_f7.Thm_P2M_Formalism_FourierDecayAlt_P_PBD_rd_pos__cb5bba46fb5e
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt NumberField Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
variable {Cb Cc : ℝ} {S : C.HidaSetting E Wp Wq} {p : ∀ v, KB.Pl (D.parOf S v) (Wp (S.pl v)) (Wq (S.pl v))}
  {f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {χ : ℝ → ℝ} {A₀ : ℝ}
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution (hB : KB.IsLeadingFormSetting Cb Cc S p f χ A₀) (v : Fin S.f) (one : Bool) (y : ℝ)
    (hy : if one then y ∈ (S.G.place (S.pl v)).cutIntervalLong S.l S.G.N else y ∈ (S.G.place (S.pl v)).cutI S.l) :
    (S.G.place (S.pl v)).core S.de S.de' S.T S.T' y ≤ J.supA S.G S.de S.de' S.T S.T' S.l one (S.pl v) := by
  obtain ⟨hg1, hg2, -, -, -, -, -, -, -, -, hG, -⟩ := id hB
  have hg : 0 < S.G.g := by
    unfold Sz.Glob.g
    exact mul_pos (Nat.cast_pos.mpr hg1) (Nat.cast_pos.mpr hg2)
  have hv : 0 < S.G.v := by
    rw [S.hv]
    have := Jx5.rd_pos' (E := E)
    linarith
  have hk : 0 < S.G.ka := by
    unfold Sz.Glob.ka
    exact div_pos Real.pi_pos hv
  have hsub := Jx5.sup_core S.G S.de S.de' S.T S.T' (S.pl v) hg hk
  have hbdd : BddAbove ((fun Y => (S.G.place (S.pl v)).core S.de S.de' S.T S.T' Y) ''
      (S.G.place (S.pl v)).cutI S.l) := by
    rw [cutI_eq]
    exact core_bdd hB v
  unfold J.supA
  cases one
  · simp only [Bool.false_eq_true, ↓reduceIte] at hy ⊢
    unfold Sz.Glob.supI
    rw [hsub]
    exact le_csSup hbdd ⟨y, hy, rfl⟩
  · simp only [↓reduceIte] at hy ⊢
    unfold Sz.Glob.cutSupLong
    rw [hsub]
    refine le_csSup (hbdd.mono (Set.image_mono ?_)) ⟨y, hy, rfl⟩
    intro Y hY
    simp only [Sz.Cfg.cutIntervalLong, Sz.Cfg.cutI, Set.mem_ofPred_eq] at hY ⊢
    refine ⟨hY.1, le_trans hY.2 ?_⟩
    have h1 := (hG v).1
    simp only [C.HidaSetting.cutHi, C.HidaSetting.cutLo] at h1
    rw [← ntop_eq_N' S]
    have h0 : (0 : ℝ) ≤ S.Ntop := Nat.cast_nonneg _
    have h3 := pow_nonneg h0 3
    linarith
end Formalism.FourierDecayAlt.P.PBL

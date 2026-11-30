-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.inverse_beta_left_positive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:57:53.962219+00:00
-- url     : https://prove2.me/submissions/b46f0c6d-1eb8-4e92-b413-3f9075febadc

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Theorems.hex_63.hex_7c.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_uh_inv_eq__074235901fe0
import Theorems.hex_02.hex_13.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_ginvH_mul
import Theorems.hex_19.hex_83.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_det_Mr_lower
import Theorems.hex_f5.hex_a5.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_eI_val
import Theorems.hex_2d.hex_cd.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_nset_wv
import Theorems.hex_99.hex_e8.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_A_uh
import Theorems.hex_c8.hex_c3.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_A_inv
import Theorems.hex_5f.hex_32.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_h_wv
import Theorems.hex_03.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_beJ_eq__bc1d9bac5803
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_4b.hex_37.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_eI_val
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_c6.hex_4b.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_eI_val
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix
noncomputable section
open RInvCB
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution : RInvBetaLeftP := by
  intro k r z h m g hz hh hm _ J
  rw [beJ_eq', beJ_eq']
  suffices key : (Mr k r (C0' k r z (h⁻¹ * m⁻¹ * g)) (fun l => bvec (J l))).det =
      (Mr k r (C0' k r z g) (fun l => bvec (J l))).det by rw [key]
  apply det_Mr_lower (d := fun p i => (m *ᵥ wv k r z p) i)
  intro p hp
  have hA : ginvH k r (h⁻¹ * m⁻¹) = m * h := by
    rw [← A_inv hh hm, uh_inv_eq' (A_uh hh hm)]; rfl
  have e : C0' k r z (h⁻¹ * m⁻¹ * g) p = ginvH k r g *ᵥ (m *ᵥ wv k r z p) := by
    simp only [C0', ginvH_mul, hA]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h_wv hh]
  rw [e]
  conv_lhs => rw [nset_wv hz hm hp]
  rw [Matrix.mulVec_add, Matrix.mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mulVec_smul]
  by_cases hi : i.val < p.val
  · have hi' : i.val < r := by omega
    simp only [if_pos hi, C0', wv, dif_pos hi', eI_val i hi']
  · simp only [if_neg hi, zero_smul]
end Formalism.FourierDecayAlt.P.CutMP

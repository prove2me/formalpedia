-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.radial_rearrangement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:20:03.258294+00:00
-- url     : https://prove2.me/submissions/db2484c5-eef7-434b-96f9-6162a95f173f

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_9e.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SiteZeroMatrixEntry
import Theorems.hex_0d.hex_b6.Thm_P2M_Formalism_FourierDecayAlt_P_CutSE_comm_inv__06a757891a3f
import Theorems.hex_a2.hex_00.Thm_P2M_Formalism_FourierDecayAlt_P_CutSE_star_inv__55253824f66b
import Theorems.hex_25.hex_0c.Thm_Formalism_FourierDecayAlt_P_CutSE_canc
import Theorems.hex_78.hex_00.Thm_Formalism_FourierDecayAlt_P_CutSE_star_ofFn_prod
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_c9.hex_18.Thm_Formalism_FourierDecayAlt_P_MAx3_G_fns_comm
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_c5.hex_78.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B3
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_a7.hex_a4.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_cbi
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_d6.hex_6c.Thm_Formalism_FourierDecayAlt_P_S3x2_coe_phi
import Theorems.hex_05.hex_6c.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_levi_embedding
import Theorems.hex_a1.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_levi_embedding_mul
import Theorems.hex_0c.hex_25.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_map
import Theorems.hex_a7.hex_ba.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_mul_levi_embedding
import Theorems.hex_f4.hex_7a.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_levi_embedding
import Theorems.hex_cf.hex_3f.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_levi_embedding_mul
import Theorems.hex_57.hex_92.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_map
import Theorems.hex_69.hex_5c.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_mul_levi_embedding
import Theorems.hex_ce.hex_ff.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_levi_embedding
import Theorems.hex_16.hex_fb.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_levi_embedding_mul
import Theorems.hex_35.hex_ab.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_map
import Theorems.hex_88.hex_3e.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_mul_levi_embedding
import Theorems.hex_32.hex_cb.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_levi_embedding
import Theorems.hex_25.hex_9d.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_levi_embedding_mul
import Theorems.hex_14.hex_77.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_map
import Theorems.hex_1f.hex_f2.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_mul_levi_embedding
import Theorems.hex_fa.hex_2b.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_levi_embedding
import Theorems.hex_e8.hex_47.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_levi_embedding_mul
import Theorems.hex_b9.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_map
import Theorems.hex_c1.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_mul_levi_embedding
import Theorems.hex_59.hex_24.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_levi_embedding
import Theorems.hex_b4.hex_ec.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_levi_embedding_mul
import Theorems.hex_d7.hex_be.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_map
import Theorems.hex_26.hex_71.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_mul_levi_embedding
import Theorems.hex_7a.hex_5d.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_levi_embedding
import Theorems.hex_35.hex_15.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_levi_embedding_mul
import Theorems.hex_75.hex_e4.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_map
import Theorems.hex_f7.hex_12.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_mul_levi_embedding
import Theorems.hex_ef.hex_48.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_levi_embedding
import Theorems.hex_f4.hex_80.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_levi_embedding_mul
import Theorems.hex_20.hex_4c.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_map
import Theorems.hex_dd.hex_64.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_mul_levi_embedding
import Theorems.hex_23.hex_ad.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_levi_embedding
import Theorems.hex_f4.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_levi_embedding_mul
import Theorems.hex_0f.hex_d6.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_map
import Theorems.hex_93.hex_2c.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_mul_levi_embedding
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_81.hex_cb.Thm_Formalism_FourierDecayAlt_TL_PT_prod
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_a3.hex_cc.Thm_PI_UnitaryGroupMassFormula_QmStar_star_ofFn_prod
import Theorems.hex_a2.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_e
import Theorems.hex_a2.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_es
import Theorems.hex_61.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_l
import Theorems.hex_8f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_e
import Theorems.hex_fb.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_es
import Theorems.hex_8f.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_l
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_e
import Theorems.hex_53.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_es
import Theorems.hex_ed.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_last
import Theorems.hex_54.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_mp
import Theorems.hex_eb.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_zero_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CCRuleCW.apO_cons
attribute [local simp] CCRuleCW.apO_nil
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x2.coe_phi
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val
attribute [local simp] Formalism.FourierDecayAlt.P.StabilizerDisintegration.RE.rearr_apply
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_snd
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] NFOne.sg_val
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
attribute [local simp] PI.QnWCellW.cN_val
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_last
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_mp
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_zero_pos


section
open scoped Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
section Col
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
end Col
section Rearr
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
end Rearr
private theorem commute_list_ofFn_prod_of_commute {A : Type} [Ring A] {r : ℕ} (a : A) (g : Fin r → A)
    (h : ∀ i, Commute a (g i)) : Commute a (List.ofFn g).prod := by
  refine Commute.list_prod_right _ _ ?_
  intro b hb
  simp only [List.mem_ofFn] at hb
  obtain ⟨i, rfl⟩ := hb
  exact h i
private theorem commute_list_ofFn_prod_ofFn_prod {A : Type} [Ring A] {r : ℕ} (g h : Fin r → A)
    (hc : ∀ i j, Commute (g i) (h j)) : Commute (List.ofFn g).prod (List.ofFn h).prod :=
  commute_list_ofFn_prod_of_commute _ _ (fun j => (commute_list_ofFn_prod_of_commute _ _ (fun i => (hc i j).symm)).symm)
private theorem list_ofFn_prod_mul_ofFn_prod_eq_one {A : Type} [Ring A] {r : ℕ} (g h : Fin r → A)
    (hgh : ∀ i, g i * h i = 1) (hc : ∀ i j, Commute (g i) (h j)) :
    (List.ofFn g).prod * (List.ofFn h).prod = 1 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    have hP : Commute (List.ofFn fun i : Fin n => g i.succ).prod (h 0) :=
      (commute_list_ofFn_prod_of_commute (h 0) _ (fun i => (hc i.succ 0).symm)).symm
    rw [mul_assoc, ← mul_assoc _ (h 0), hP.eq, mul_assoc, ← mul_assoc (g 0), hgh 0, one_mul,
      ih (fun i => g i.succ) (fun i => h i.succ) (fun i => hgh _) (fun i j => hc _ _)]
private theorem commute_of_commute_mul_of_left_inv {A : Type} [Ring A] {G Gi x y : A} (h1 : Gi * G = 1)
    (hGx : Commute (G * x) y) (hG : Commute G y) : Commute x y := by
  show x * y = y * x
  calc x * y = Gi * (G * x) * y := by rw [← mul_assoc Gi, h1, one_mul]
    _ = Gi * ((G * x) * y) := mul_assoc _ _ _
    _ = Gi * (y * (G * x)) := by rw [hGx.eq]
    _ = Gi * (y * G * x) := by rw [← mul_assoc y]
    _ = Gi * (G * y * x) := by rw [← hG.eq]
    _ = y * x := by rw [mul_assoc G, ← mul_assoc Gi, h1, one_mul]
end Formalism.FourierDecayAlt.P.CutSE
end
end

set_option autoImplicit false
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution : RDRearr := by
  intro A _ _ _ _ r hr L st s Y f fi hS hSL hLS hSC hW hY hYi hY1i hGa
  have hfc : ∀ a ∈ Set.range L.c ∪ Set.range L.ci ∪ Set.range L.cb ∪ Set.range L.cbi ∪
      {L.ζ, L.ζi, L.ζb, L.ζbi, L.GG, L.GGi}, ∀ b ∈ Set.range L.c ∪ Set.range L.ci ∪ Set.range L.cb ∪
      Set.range L.cbi ∪ {L.ζ, L.ζi, L.ζb, L.ζbi, L.GG, L.GGi}, Commute a b := L.fns_comm
  have hY1 : star (Y + 1) = Y + 1 := by simp [hY]
  obtain ⟨hx0, hx0'⟩ := hLS.x_xi Y hYi
  obtain ⟨hx1, hx1'⟩ := hLS.x_xi (Y + 1) hY1i
  have hWz := hW.2.2.2.2.2.2.2.2.1
  have hWQ := hW.2.2.2.2.2.2.2.2.2
  have hfG : Commute f L.GG := hWz _ (by simp [Fr.zfns])
  have hfGi : Commute f L.GGi := hWz _ (by simp [Fr.zfns])
  have hfl : ∀ l, Commute f (L.c l) ∧ Commute f (L.ci l) ∧ Commute f (L.cb l) ∧ Commute f (L.cbi l) := by
    intro l
    by_cases hl : l = ⟨0, hr⟩
    · subst hl
      exact ⟨hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1⟩
    · have h8 := hW.2.2.2.2.2.2.2.1 l hl
      exact ⟨h8 _ (by simp [coordOps]), h8 _ (by simp [coordOps]), h8 _ (by simp [coordOps]),
        h8 _ (by simp [coordOps])⟩
  have hfD : Commute f L.Dr := commute_list_ofFn_prod_of_commute _ _ (fun i => (hfl i).1)
  have hfDi : Commute f L.Dri := commute_list_ofFn_prod_of_commute _ _ (fun i => (hfl i).2.1)
  have hxg : ∀ Z l y, y ∈ coordOps L l → Commute L.GG y → Commute (st.x Z) y :=
    fun Z l y hy hG => commute_of_commute_mul_of_left_inv L.GGi_GG (by rw [← hLS.tau]; exact hSC Z 1 1 l y hy) hG
  have hxDb : ∀ Z, Commute (st.x Z) L.Drb := fun Z =>
    commute_list_ofFn_prod_of_commute _ _ (fun i => hxg Z i _ (by simp [coordOps]) (hfc _ (by simp) _ (by simp)))
  have hxG : ∀ Z, Commute (st.x Z) L.GG := fun Z => hLS.x_fn Z _ (by simp [Fr.zfns])
  have hxGi : ∀ Z, Commute (st.x Z) L.GGi := fun Z => hLS.x_fn Z _ (by simp [Fr.zfns])
  have hxiDb0 : Commute (st.xi Y) L.Drb := (comm_inv' (hxDb Y).symm hx0 hx0').symm
  have hxiDb1 : Commute (st.xi (Y + 1)) L.Drb := (comm_inv' (hxDb (Y + 1)).symm hx1 hx1').symm
  have hxiG0 : Commute (st.xi Y) L.GG := (comm_inv' (hxG Y).symm hx0 hx0').symm
  have hxiG1 : Commute (st.xi (Y + 1)) L.GG := (comm_inv' (hxG (Y + 1)).symm hx1 hx1').symm
  have hxiGi0 : Commute (st.xi Y) L.GGi := (comm_inv' (hxGi Y).symm hx0 hx0').symm
  have hxiGi1 : Commute (st.xi (Y + 1)) L.GGi := (comm_inv' (hxGi (Y + 1)).symm hx1 hx1').symm
  have hfx1 : Commute f (st.x (Y + 1)) :=
    (commute_of_commute_mul_of_left_inv L.GGi_GG (by rw [← hLS.tau]; exact (hWQ (Y + 1) 1 1).symm) hfG.symm).symm
  have hfxi1 : Commute f (st.xi (Y + 1)) := comm_inv' hfx1 hx1 hx1'
  have hGiDb : Commute L.GGi L.Drb := commute_list_ofFn_prod_of_commute _ _ (fun i => hfc _ (by simp) _ (by simp))
  have hDbDi : Commute L.Drb L.Dri := commute_list_ofFn_prod_ofFn_prod _ _ (fun i j => hfc _ (by simp) _ (by simp))
  have hDDi : L.Dr * L.Dri = 1 := list_ofFn_prod_mul_ofFn_prod_eq_one _ _ L.c_ci (fun i j => hfc _ (by simp) _ (by simp))
  have hDiD : L.Dri * L.Dr = 1 := list_ofFn_prod_mul_ofFn_prod_eq_one _ _ L.ci_c (fun i j => hfc _ (by simp) _ (by simp))
  have hDbDbi : L.Drb * L.Drbi = 1 :=
    list_ofFn_prod_mul_ofFn_prod_eq_one _ _ L.cb_cbi (fun i j => hfc _ (by simp) _ (by simp))
  have hDbiDb : L.Drbi * L.Drb = 1 :=
    list_ofFn_prod_mul_ofFn_prod_eq_one _ _ L.cbi_cb (fun i j => hfc _ (by simp) _ (by simp))
  have hsD : star L.Dr = L.Drb :=
    star_ofFn_prod _ _ (fun i => (hS i).2.2.1) (fun i j => hfc _ (by simp) _ (by simp))
  have hsDb : star L.Drb = L.Dr :=
    star_ofFn_prod _ _ (fun i => (hS i).2.2.2.1) (fun i j => hfc _ (by simp) _ (by simp))
  have hsDi : star L.Dri = L.Drbi :=
    star_ofFn_prod _ _ (fun i => (hS i).2.2.2.2.1) (fun i j => hfc _ (by simp) _ (by simp))
  have hsDbi : star L.Drbi = L.Dri :=
    star_ofFn_prod _ _ (fun i => (hS i).2.2.2.2.2) (fun i j => hfc _ (by simp) _ (by simp))
  have hzb : star L.ζb = L.ζ := by rw [← hSL.1, star_star]
  have hGs : star L.GG = L.GG := by
    rw [L.GG_def, star_sub, star_mul, hzb, hSL.1, ← algebraMap_star_comm, hSL.2.2]
  have hGis : star L.GGi = L.GGi := star_inv' hGs L.GG_GGi L.GGi_GG
  have hx1s : star (st.x (Y + 1)) = st.x (Y + 1) := hLS.x_star (Y + 1) hY1
  have hxi1s : star (st.xi (Y + 1)) = st.xi (Y + 1) := star_inv' hx1s hx1 hx1'
  have hQ1s : star (st.QQ (Y + 1) 0 1) = st.QQ (Y + 1) 1 0 := by
    have := congrFun (congrFun (hLS.start.herm (Y + 1) hY1) 1) 0
    simpa [Matrix.conjTranspose_apply] using this
  have B1 : L.Dr * (f * (L.Dri * (L.Drbi * (L.GGi * (st.xi Y * (L.Drb * st.QQ Y 1 0)))))) =
      f * (L.GGi * (st.xi Y * st.QQ Y 1 0)) := by
    rw [hfD.symm.left_comm, canc hDDi, hxiDb0.left_comm, hGiDb.left_comm, canc hDbiDb]
  have B2 : L.Dr * (f * (L.Dri * (L.Drbi * (L.GGi * (st.xi Y * (L.Drb * (L.GG * st.x Y))))))) = f := by
    rw [hfD.symm.left_comm, canc hDDi, hxiDb0.left_comm, hGiDb.left_comm, canc hDbiDb,
      hxiG0.left_comm, canc L.GGi_GG, hx0', mul_one]
  have B3 : L.Drb * (st.xi (Y + 1) * (L.GGi * (L.Dri * (L.Drbi * (f * L.Dr))))) =
      st.xi (Y + 1) * (L.GGi * f) := by
    rw [hxiDb1.symm.left_comm, hGiDb.symm.left_comm, hDbDi.left_comm, canc hDbDbi, hfDi.symm.left_comm,
      hDiD, mul_one]
  have B4 : st.x (Y + 1) * (L.GG * (L.Drb * (st.xi (Y + 1) * (L.GGi * (L.Dri * (L.Drbi * (f * L.Dr))))))) =
      f := by
    rw [B3, hxiG1.symm.left_comm, canc L.GG_GGi, canc hx1]
  have hfQ : Commute f (star (st.QQ (Y + 1) 0 1)) := by
    rw [hQ1s]
    exact hWQ (Y + 1) 1 0
  have hG' : st.xi Y * L.GGi * st.QQ Y 1 0 = star (st.QQ (Y + 1) 0 1) * (L.GGi * st.xi (Y + 1)) := by
    have := congrArg star hGa
    rwa [star_star, star_mul, star_mul, hGis, hxi1s] at this
  have E3 : f * (L.GGi * (st.xi Y * st.QQ Y 1 0)) =
      star (st.QQ (Y + 1) 0 1) * (st.xi (Y + 1) * (L.GGi * f)) := by
    calc f * (L.GGi * (st.xi Y * st.QQ Y 1 0)) = f * (st.xi Y * L.GGi * st.QQ Y 1 0) := by
          rw [← mul_assoc L.GGi, hxiGi0.symm.eq]
      _ = f * (star (st.QQ (Y + 1) 0 1) * (L.GGi * st.xi (Y + 1))) := by rw [hG']
      _ = star (st.QQ (Y + 1) 0 1) * (f * (L.GGi * st.xi (Y + 1))) := by
          rw [← mul_assoc, hfQ.eq, mul_assoc]
      _ = star (st.QQ (Y + 1) 0 1) * (st.xi (Y + 1) * (L.GGi * f)) := by
          rw [hfGi.left_comm, hfxi1.eq, hxiGi1.symm.left_comm]
  have E1 : star (thR L st Y 0) * f * thR L st Y 1 =
      star (L.Avr (Y + 1)) * (L.Dr * (f * (L.Dri * (L.Drbi * (L.GGi * (st.xi Y * (L.Drb *
        (L.GG * st.x Y)))))))) * L.Br Y +
      star (L.Avr (Y + 1)) * (L.Dr * (f * (L.Dri * (L.Drbi * (L.GGi * (st.xi Y * (L.Drb *
        st.QQ Y 1 0))))))) * L.Ar Y := by
    rw [show thR L st Y 0 = L.Drb * L.Avr (Y + 1) from rfl,
      show thR L st Y 1 = L.Dri * L.Drbi * L.GGi * st.xi Y *
        (L.Drb * (st.QQ Y 1 0 * L.Ar Y + st.QQ Y 1 1 * L.Br Y)) from rfl, hLS.tau, star_mul, hsDb]
    simp only [mul_add, add_mul, mul_assoc]
    all_goals abel
  have E2 : star (thR L st Y 2) * f * thR L st Y 3 =
      star (L.Bvr (Y + 1)) * (st.x (Y + 1) * (L.GG * (L.Drb * (st.xi (Y + 1) * (L.GGi * (L.Dri *
        (L.Drbi * (f * L.Dr)))))))) * L.Ar Y +
      star (L.Avr (Y + 1)) * (star (st.QQ (Y + 1) 0 1) * (L.Drb * (st.xi (Y + 1) * (L.GGi * (L.Dri *
        (L.Drbi * (f * L.Dr))))))) * L.Ar Y := by
    rw [show thR L st Y 2 = L.Dri * L.Drbi * L.GGi * st.xi (Y + 1) *
        (L.Dr * (st.QQ (Y + 1) 0 1 * L.Avr (Y + 1) + st.QQ (Y + 1) 1 1 * L.Bvr (Y + 1))) from rfl,
      show thR L st Y 3 = L.Dr * L.Ar Y from rfl, hLS.tau]
    simp only [star_mul, star_add, hsD, hsDi, hsDbi, hGis, hxi1s, hx1s, hGs, mul_add, add_mul, mul_assoc]
    all_goals abel
  rw [E1, E2, B2, B1, B4, B3, E3]
  abel
end Formalism.FourierDecayAlt.P.CutSE

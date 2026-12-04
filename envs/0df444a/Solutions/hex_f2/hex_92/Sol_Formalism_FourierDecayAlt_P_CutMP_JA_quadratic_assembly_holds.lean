-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.quadratic_assembly_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:14:50.598364+00:00
-- url     : https://prove2.me/submissions/40d5173e-9f0f-48bf-a573-813e23a77c83

import Definitions.hex_a0.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAQQ
import Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_e4.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SeminormCompletion
import Definitions.hex_6a.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAsm
import Theorems.hex_f0.hex_77.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_list_sum_comm
import Theorems.hex_bb.hex_ed.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_list_mul_sum
import Theorems.hex_f2.hex_cf.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_ipA_sum_left
import Theorems.hex_68.hex_25.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_ipA_sum_right
import Theorems.hex_48.hex_f0.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_pairing_integrable_of_square_integrable
import Theorems.hex_8c.hex_26.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_ja_arith
import Theorems.hex_2c.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_van_applyL
import Theorems.hex_f4.hex_e7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_van_mulG
import Theorems.hex_a5.hex_e2.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_apply_list_preserves_smooth_forms
import Theorems.hex_5a.hex_91.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_adjoint_list_preserves_smooth_forms
import Theorems.hex_59.hex_3b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_trJ_van
import Theorems.hex_4b.hex_df.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_Rz_mul
import Theorems.hex_5e.hex_d7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_Rz_closure
import Theorems.hex_cc.hex_a8.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_Rz_hat
import Theorems.hex_ae.hex_2f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_Rz_word
import Theorems.hex_4c.hex_5c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_Ctx_Ch_nonneg
import Theorems.hex_df.hex_24.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_Ctx_applyL_loc
import Theorems.hex_49.hex_c7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_Ctx_adjL_loc
import Theorems.hex_fa.hex_ec.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_Ctx_chain
import Theorems.hex_7b.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_cutCoef_of_glob
import Theorems.hex_c9.hex_b2.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_cutCoef_mono
import Theorems.hex_b6.hex_77.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_mul__sum_d2d6fa083392
import Theorems.hex_87.hex_a6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_builtOW_mono
import Theorems.hex_4f.hex_0e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_weight_budget_linear_inequality
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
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
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_70.hex_db.Thm_Formalism_FourierDecayAlt_P_C2x4_chain
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_ab.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_actA_mul
import Theorems.hex_4a.hex_70.Thm_Formalism_FourierDecayAlt_P_CutMP_actA_mul
import Theorems.hex_59.hex_73.Thm_Formalism_FourierDecayAlt_P_CutMP_jd_actA_listsum
import Theorems.hex_91.hex_8d.Thm_Formalism_FourierDecayAlt_P_CutMP_jd_actA_smulR
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_8b.hex_42.Thm_Formalism_FourierDecayAlt_P_MAx3_F_actA_mul
import Theorems.hex_00.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_ipA_sum_left
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_00.hex_42.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_chain
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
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
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_6b.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x6_conj_conj
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_1c.hex_38.Thm_PI_UnitaryCorollaryDerivatives_CRH_chain
import Theorems.hex_2f.hex_3a.Thm_PI_UnitaryGroupMassFormula_QmMove_chain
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] NFOne.sg_val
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



set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP Classical
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution : JAAssembleQQ := by
  intro hHat _ _ _ _ _ hBdd _ _ hPhi hStar hGrp hLoc hFFs
  obtain ⟨Cj, hCj, hHat⟩ := hHat
  obtain ⟨Cb1, Cb, hCb, hBdd⟩ := hBdd
  obtain ⟨Cp, hPhi⟩ := hPhi
  obtain ⟨Cs, hStar⟩ := hStar
  obtain ⟨Cgr, Cg1, hCg1, hGrp⟩ := hGrp
  obtain ⟨Cl, Cg2, hCg2, hLoc⟩ := hLoc
  obtain ⟨Cf, hFFs⟩ := hFFs
  set Sg : ℝ := Cg1 + Cg2 + Cb with hSg
  set Kb : ℝ := 200 * (1 + |Cl| + |Cgr|) * (1 + Cj) * (1 + Sg) with hKb
  set Cbig : ℝ := max (max (max Cj Cb1) (max Cp Cs)) (max (max Cgr Cl) (max Cf Kb)) with hCbig
  refine ⟨Cbig, ?_⟩
  intro E _ _ _ Wp Wq _ _ _ _ _ _ S T f χ ν' m₀ top A₀ hB v e L hFr hGa hQQ hL hJf
  have hSg0 : 0 ≤ Sg := by positivity
  have hR0 : (0 : ℝ) ≤ S.G.r := Nat.cast_nonneg _
  have hR1 : (0 : ℝ) ≤ (S.G.r : ℝ) + 1 := by linarith

  have hHatP := hHat E Wp Wq S T f χ ν' m₀ top A₀ (builtOW_mono (by simp [hCbig]) hB) v e L hFr hGa hQQ hL
  have hBddP := hBdd E Wp Wq S T f χ ν' m₀ top A₀ (builtOW_mono (by simp [hCbig]) hB) v e L hFr hGa hQQ hL
  have hPhiP := hPhi E Wp Wq S T f χ ν' m₀ top A₀ (builtOW_mono (by simp [hCbig]) hB) v e hFr
  have hStarP := hStar E Wp Wq S T f χ ν' m₀ top A₀ (builtOW_mono (by simp [hCbig]) hB) v e L hFr hGa hL
  have hGrpP := hGrp E Wp Wq S T f χ ν' m₀ top A₀ (builtOW_mono (by simp [hCbig]) hB) v e hFr
  obtain ⟨hLbase, hLop, hLadj, hLphi, -, -, hLmono, hLL2⟩ :=
    hLoc E Wp Wq S T f χ ν' m₀ top A₀ (builtOW_mono (by simp [hCbig]) hB) v
  have hFFP := hFFs E Wp Wq S T f χ ν' m₀ top A₀ (builtOW_mono (by simp [hCbig]) hB) v

  have hPl : Q.IsPlace (D.parOf S v) (T v).base.z (T v).base.z' (T v).base.π (T v).base.π' :=
    (hB.1.2.2.2.1.2 v).2.2.2.1
  have hTT : (D.parOf S v).TT = Tz S.G.k S.G.r (T v).base.z * Tz S.G.k S.G.r (T v).base.z' := by
    rw [hPl.2.2.2.1, hPl.2.2.2.2.1]; rfl
  have hInCC : ∀ m : ℕ, B.InCC A₀ m (f v) := (hB.1.2.2.2.1.2 v).2.2.2.2.1
  have hCk : B.CkOn ⊤ (B.GV S.G.k S.G.r) (f v) := hB.1.2.2.2.2.2.2.2.2.2.1 v
  have hBud := hB.1.2.2.2.2.2.2.2.2.2.2.2.1

  set R : ℝ := (S.G.r : ℝ) with hR
  set n : ℝ := nDim S.G.k S.G.r with hn
  set N : ℝ := (S.Ntop : ℝ) with hN
  have hn1 : 1 ≤ n := by rw [hn]; unfold nDim; push_cast; linarith [(Nat.cast_nonneg S.G.k : (0:ℝ) ≤ S.G.k)]
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set Bg : ℝ := Sg * (R + 1) with hBg
  have hBg0 : 0 ≤ Bg := by positivity
  have hCg1B : Cg1 * (R + 1) ≤ Bg := mul_le_mul_of_nonneg_right (by linarith) hR1
  have hCg2B : Cg2 * (R + 1) ≤ Bg := mul_le_mul_of_nonneg_right (by linarith) hR1
  have hCbB : Cb * (R + 1) ≤ Bg := mul_le_mul_of_nonneg_right (by linarith) hR1
  obtain ⟨c, hcB, hcD, hcO, hcL, hcG⟩ : ∃ c : Ctx S T v e, c.Bg = Bg ∧ c.Dh = Cj * (R + 1) * n ∧ c.Oh = Cj * n ∧
      c.Cl = Cl ∧ c.Cgr = Cgr := ⟨
    { Bg := Bg, Dh := Cj * (R + 1) * n, Oh := Cj * n, Cl := Cl, Cgr := Cgr
      hBg := hBg0
      hDh := by positivity
      hOh := by positivity
      hFF := hFFP
      hOp := fun Θ d A J hd hΘ hc hT hJ hF => hLop Θ d Bg A J hd hCg2B hΘ hc hT hJ hF
      hAdj := fun Θ d A J hd hΘ hc hT hJ hF => hLadj Θ d Bg A J hd hCg2B hΘ hc hT hJ hF
      hMono := fun A A' J h hJ => hLmono Bg A A' J h hJ
      hGA := fun Θ d hd hΘ hc ε hε J₁ J₂ h1 h2 hv hF1 hF2 => hGrpP Θ d Bg hd hCg1B hΘ hc ε hε J₁ J₂ h1 h2 hv hF1 hF2 },
    rfl, rfl, rfl, rfl, rfl⟩

  have hBddR : ∀ b ∈ MA.bddSet (D.parOf S v) L, ∃ Θ : OpT S v, Good S T v c.Bg c.Dh c.Oh Θ ∧ Lt S T v c.Bg Θ ∧
      ∀ J ∈ smoothFormsPositiveCone S T v, MA.actA (D.parOf S v) b (trJ S T v e J) = trJ S T v e (B.opApply Θ J) := by
    intro b hb
    obtain ⟨Θ, h0, hA, hc, hJ⟩ := hBddP b hb
    have hc' : CutCoef S T v Θ 0 c.Bg := by rw [hcB]; exact cutCoef_mono hCbB hc
    exact ⟨Θ, ⟨hA, Or.inl ⟨h0, hc'⟩⟩, ⟨h0, hc'⟩, fun J hJF => (hJ J hJF).2.2⟩
  have hHatR : ∀ X ∈ MA.hatSet (D.parOf S v) L, ∃ ts : List (MA.A (D.parOf S v) (MA.DQ (D.parOf S v)) × OpT S v),
      (∀ t ∈ ts, t.1 ∈ Submonoid.closure (MA.bddSet (D.parOf S v) L) ∧ Good S T v c.Bg c.Dh c.Oh t.2) ∧
      ∀ J ∈ smoothFormsPositiveCone S T v, MA.actA (D.parOf S v) X (trJ S T v e J) =
        (ts.map fun t => MA.actA (D.parOf S v) t.1 (trJ S T v e (B.opApply t.2 J))).sum := by
    intro X hX
    obtain ⟨ts, h1, h2⟩ := hHatP X hX
    refine ⟨ts, fun t ht => ?_, h2⟩
    obtain ⟨hb, hs, hcm, hg, ho⟩ := h1 t ht
    refine ⟨hb, ⟨hs, hcm⟩, Or.inr ⟨?_, ?_⟩⟩
    · rw [hcD, hcB]; exact cutCoef_of_glob hg hBg0
    · rw [hcO]; exact ho
  have hHat1 := Rz_hat c.hFF hBddR hHatR

  intro φ ε hε hφ h0 hld b hb X hX vw w hlen ha
  have hJfF : B.JF (T v).base (f v) ∈ smoothFormsPositiveCone S T v := hJf
  obtain ⟨tsU, hU1, hU2⟩ := Rz_mul c.hFF (Rz_closure c.hFF hBddR b hb)
    (Rz_word c.hFF hHat1 vw (fun a h => ha a (List.mem_append_left _ h)))
  obtain ⟨tsW, hW1, hW2⟩ := Rz_word c.hFF hHat1 w (fun a h => ha a (List.mem_append_right _ h))
  obtain ⟨tsX, hX1, hX2⟩ := hHat1 X hX

  have hAB : B.AB S.G.k S.G.r ≤ 2 * n * (R + 1) + 1 := by
    unfold B.AB
    rw [hn, hR]; unfold nDim; push_cast
    have hk : (0 : ℝ) ≤ S.G.k := Nat.cast_nonneg _
    nlinarith
  have hKbA : Kb * ((R + 1) ^ 4 * (N * n ^ 2 + n ^ 3)) ≤ A₀ := by
    have hW0 : 0 ≤ (R + 1) ^ 4 * (N * n ^ 2 + n ^ 3) := by positivity
    have hle : Kb ≤ Cbig := by simp [hCbig]
    calc Kb * ((R + 1) ^ 4 * (N * n ^ 2 + n ^ 3)) ≤ Cbig * ((R + 1) ^ 4 * (N * n ^ 2 + n ^ 3)) :=
          mul_le_mul_of_nonneg_right hle hW0
      _ ≤ A₀ := by
        have e : Cbig * ((R + 1) ^ 4 * (N * n ^ 2 + n ^ 3)) = Cbig * ((S.G.r : ℝ) + 1) ^ 4 *
            ((S.Ntop : ℝ) * (2 * (S.G.r : ℝ) + S.G.k + 1) ^ 2 + (2 * (S.G.r : ℝ) + S.G.k + 1) ^ 3) := by
          rw [hn, hR, hN]; unfold nDim; push_cast; ring
        rw [e]; exact hBud
  obtain ⟨hTop, hTga, hL2⟩ := ja_arith Cj Cl Cgr Sg R n N A₀ (B.AB S.G.k S.G.r) hCj hSg0 hR0 hn1 hN0 hAB hKbA
  have hCh := c.Ch_nonneg
  have hChE : c.Ch = Cj * (R + 1) * n + 2 * (Sg * (R + 1)) * (Cj * n) := by unfold Ctx.Ch; rw [hcD, hcB, hcO]
  have hTop' : c.Top ≤ A₀ - (2 * N + 2) * c.Ch := by unfold Ctx.Top; rw [hChE, hcL, hcO, hcD, hcB]; exact hTop
  have hTga' : c.Tga ≤ A₀ - (2 * N + 2) * c.Ch := by unfold Ctx.Tga; rw [hChE, hcG, hcO, hcD, hcB]; exact hTga
  have hL2' : Cl * ((S.G.r : ℝ) + 1) ^ 2 * nDim S.G.k S.G.r + 5 * c.Bg ≤ A₀ - (2 * N + 2) * c.Ch := by
    rw [hChE, hcB]; exact hL2
  have hlenR : (vw.length : ℝ) + w.length + 1 ≤ 2 * N + 2 := by
    have := hlen; rw [hN]; exact_mod_cast this
  have hbud : ∀ a b' : ℕ, (a : ℝ) + b' ≤ 2 * N + 2 → A₀ - (2 * N + 2) * c.Ch ≤ A₀ - a * c.Ch - b' * c.Ch :=
    fun a b' hab => weight_budget_linear_inequality A₀ (2 * N + 2) c.Ch a b' hCh hab

  have hJfL : LocCC S T v A₀ c.Bg (B.JF (T v).base (f v)) := by rw [hcB]; exact hLbase (f v) A₀ Bg hCk hInCC hJfF hBg0
  have hLt : ∀ t ∈ tsU, LocCC S T v (A₀ - heavy S T v c.Bg t.2 * c.Ch) c.Bg (applyL S v t.2 (B.JF (T v).base (f v))) ∧
      applyL S v t.2 (B.JF (T v).base (f v)) ∈ smoothFormsPositiveCone S T v := by
    intro t ht
    have hh : (heavy S T v c.Bg t.2 : ℝ) ≤ vw.length := by exact_mod_cast (by simpa using (hU1 t ht).2)
    refine ⟨c.applyL_loc t.2 (hU1 t ht).1 A₀ _ hJfL hJfF ?_, apply_list_preserves_smooth_forms c.hFF _ (fun Θ h => ((hU1 t ht).1 Θ h).1) hJfF⟩
    have := hbud (heavy S T v c.Bg t.2) 0 (by push_cast; linarith)
    push_cast at this; linarith

  have hWs : ∀ s ∈ tsW, LocCC S T v (A₀ - heavy S T v c.Bg s.2 * c.Ch) c.Bg (applyL S v s.2 (B.JF (T v).base (f v))) ∧
      applyL S v s.2 (B.JF (T v).base (f v)) ∈ smoothFormsPositiveCone S T v := by
    intro s hs
    have hh : (heavy S T v c.Bg s.2 : ℝ) ≤ w.length := by exact_mod_cast (hW1 s hs).2
    refine ⟨c.applyL_loc s.2 (hW1 s hs).1 A₀ _ hJfL hJfF ?_, apply_list_preserves_smooth_forms c.hFF _ (fun Θ h => ((hW1 s hs).1 Θ h).1) hJfF⟩
    have := hbud (heavy S T v c.Bg s.2) 0 (by push_cast; linarith)
    push_cast at this; linarith
  have hKt : ∀ t ∈ tsU, LocCC S T v (A₀ - heavy S T v c.Bg t.2 * c.Ch) c.Bg
        (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v)))) ∧
      mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v))) ∈ smoothFormsPositiveCone S T v ∧
      Van S T v ε (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v)))) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hLt t ht
    have hF := (hPhiP φ hφ _ h2).1
    refine ⟨?_, hF, van_mulG h0 _⟩
    rw [hcB] at h1 ⊢
    exact hLphi φ Bg _ _ hφ hld hCg2B h1 hF
  have hL2c : ∀ (A : ℝ) (J : GFn S v), A₀ - (2 * N + 2) * c.Ch ≤ A → LocCC S T v A c.Bg J →
      ∀ π, IntegrableOn (fun q => ‖MA.evQ (D.parOf S v) (trJ S T v e J π) q‖ ^ 2)
        {q | ε ≤ MA.Gq (D.parOf S v) q} (MA.mu0 (D.parOf S v).r (D.parOf S v).TT) := by
    intro A J hA hJ
    rw [hcB] at hJ hL2'
    exact hLL2 Bg A ε J e hFr hBg0 hε (by linarith) hJ
  have key : ∀ t ∈ tsU, ∀ x ∈ tsX, ∀ s ∈ tsW,
      MA.ipA (D.parOf S v) (trJ S T v e (applyL S v x.2 (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v))))))
          (trJ S T v e (applyL S v s.2 (B.JF (T v).base (f v)))) =
        MA.ipA (D.parOf S v) (trJ S T v e (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v)))))
          (trJ S T v e (adjL S v x.2 (applyL S v s.2 (B.JF (T v).base (f v))))) ∧
      PI (D.parOf S v) (trJ S T v e (applyL S v x.2 (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v))))))
          (trJ S T v e (applyL S v s.2 (B.JF (T v).base (f v)))) ∧
      PI (D.parOf S v) (trJ S T v e (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v)))))
          (trJ S T v e (adjL S v x.2 (applyL S v s.2 (B.JF (T v).base (f v))))) := by
    intro t ht x hx s hs
    obtain ⟨hKL, hKF, hKv⟩ := hKt t ht
    obtain ⟨hHL, hHF⟩ := hWs s hs
    have ht' : (heavy S T v c.Bg t.2 : ℝ) ≤ vw.length := by exact_mod_cast (by simpa using (hU1 t ht).2)
    have hx' : (heavy S T v c.Bg x.2 : ℝ) ≤ 1 := by exact_mod_cast (hX1 x hx).2
    have hs' : (heavy S T v c.Bg s.2 : ℝ) ≤ w.length := by exact_mod_cast (hW1 s hs).2
    have b1 := hbud (heavy S T v c.Bg t.2) (heavy S T v c.Bg x.2) (by linarith)
    have b2 := hbud (heavy S T v c.Bg s.2) (heavy S T v c.Bg x.2) (by linarith)
    have b3 : A₀ - (2 * N + 2) * c.Ch ≤ A₀ - heavy S T v c.Bg s.2 * c.Ch := by
      have := hbud (heavy S T v c.Bg s.2) 0 (by push_cast; linarith)
      simpa using this
    have b4 : A₀ - (2 * N + 2) * c.Ch ≤ A₀ - heavy S T v c.Bg t.2 * c.Ch := by
      have := hbud (heavy S T v c.Bg t.2) 0 (by push_cast; linarith)
      simpa using this
    have hA1 := c.applyL_loc x.2 (hX1 x hx).1 _ _ hKL hKF (le_trans hTop' b1)
    have hA2 := c.adjL_loc x.2 (hX1 x hx).1 _ _ hHL hHF (le_trans hTop' b2)
    refine ⟨c.chain hε x.2 (hX1 x hx).1 _ _ _ _ hKL hKF hKv hHL hHF (le_trans hTop' b1) (le_trans hTga' b1)
      (le_trans hTop' b2) (le_trans hTga' b2), ?_, ?_⟩
    · exact pairing_integrable_of_square_integrable (trJ_van e hTT (van_applyL x.2 hKv)) (hL2c _ _ b1 hA1) (hL2c _ _ b3 hHL)
    · exact pairing_integrable_of_square_integrable (trJ_van e hTT hKv) (hL2c _ _ b4 hKL) (hL2c _ _ b2 hA2)

  have hStarX : ∀ J ∈ smoothFormsPositiveCone S T v, MA.actA (D.parOf S v) (star X) (trJ S T v e J) =
      (tsX.map fun x => (starRingEnd ℂ x.1) • trJ S T v e (adjL S v x.2 J)).sum :=
    hStarP X (Submonoid.subset_closure (Set.mem_union_left _ hX)) tsX (fun x hx Θ hΘ => ((hX1 x hx).1 Θ hΘ).1)
      (fun J hJ => ⟨fun x hx => ⟨apply_list_preserves_smooth_forms c.hFF _ (fun Θ h => ((hX1 x hx).1 Θ h).1) hJ,
        adjoint_list_preserves_smooth_forms c.hFF _ (fun Θ h => ((hX1 x hx).1 Θ h).1) hJ⟩, hX2 J hJ⟩)
  have hu : (fun π => MA.toSm (D.parOf S v) (fun q => (φ (MA.Gq (D.parOf S v) q) : ℂ)) *
        MA.actA (D.parOf S v) (b * vw.prod) (trJ S T v e (B.JF (T v).base (f v))) π) =
      (tsU.map fun t => t.1 • trJ S T v e (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v))))).sum := by
    rw [hU2 _ hJfF, mulφ_sum]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    congr 1
    exact ((hPhiP φ hφ _ (hLt t ht).2).2).symm
  have hwj := hW2 _ hJfF
  rw [hu, actA_mul, hwj, jd_actA_listsum (D.parOf S v) X, jd_actA_listsum (D.parOf S v) (star X)]
  have e1 : (tsU.map fun t => MA.actA (D.parOf S v) X
        (t.1 • trJ S T v e (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v)))))) =
      tsU.map fun t => t.1 • (tsX.map fun x =>
        x.1 • trJ S T v e (applyL S v x.2 (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v)))))).sum :=
    List.map_congr_left fun t ht => by rw [jd_actA_smulR, hX2 _ (hKt t ht).2.1]
  have e2 : (tsW.map fun s => MA.actA (D.parOf S v) (star X) (s.1 • trJ S T v e (applyL S v s.2 (B.JF (T v).base (f v))))) =
      tsW.map fun s => s.1 • (tsX.map fun x =>
        (starRingEnd ℂ x.1) • trJ S T v e (adjL S v x.2 (applyL S v s.2 (B.JF (T v).base (f v))))).sum :=
    List.map_congr_left fun s hs => by rw [jd_actA_smulR, hStarX _ (hWs s hs).2]
  rw [e1, e2]

  have hPIA : ∀ t ∈ tsU, ∀ x ∈ tsX, PI (D.parOf S v)
      (trJ S T v e (applyL S v x.2 (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v))))))
      ((tsW.map fun s => s.1 • trJ S T v e (applyL S v s.2 (B.JF (T v).base (f v)))).sum) :=
    fun t ht x hx => (ipA_sum_right _ tsW (fun s => s.1) _ (fun s hs => (key t ht x hx s hs).2.1)).2
  have hPIU : ∀ t ∈ tsU, PI (D.parOf S v)
      ((tsX.map fun x => x.1 • trJ S T v e (applyL S v x.2 (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v)))))).sum)
      ((tsW.map fun s => s.1 • trJ S T v e (applyL S v s.2 (B.JF (T v).base (f v)))).sum) :=
    fun t ht => (ipA_sum_left tsX (fun x => x.1) _ _ (hPIA t ht)).2
  have hPIB : ∀ t ∈ tsU, ∀ s ∈ tsW, PI (D.parOf S v)
      (trJ S T v e (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v)))))
      ((tsX.map fun x => (starRingEnd ℂ x.1) • trJ S T v e (adjL S v x.2 (applyL S v s.2 (B.JF (T v).base (f v))))).sum) :=
    fun t ht s hs => (ipA_sum_right _ tsX (fun x => starRingEnd ℂ x.1) _ (fun x hx => (key t ht x hx s hs).2.2)).2
  have hPIR : ∀ t ∈ tsU, PI (D.parOf S v)
      (trJ S T v e (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v)))))
      ((tsW.map fun s => s.1 • (tsX.map fun x =>
        (starRingEnd ℂ x.1) • trJ S T v e (adjL S v x.2 (applyL S v s.2 (B.JF (T v).base (f v))))).sum).sum) :=
    fun t ht => (ipA_sum_right _ tsW (fun s => s.1) _ (hPIB t ht)).2
  refine ((ipA_sum_left tsU (fun t => t.1) _ _ hPIU).1).trans (Eq.trans ?_ ((ipA_sum_left tsU (fun t => t.1) _ _ hPIR).1).symm)
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  refine congrArg (fun z => t.1 * z) ?_
  refine ((ipA_sum_left tsX (fun x => x.1) _ _ (hPIA t ht)).1).trans
    (Eq.trans ?_ ((ipA_sum_right _ tsW (fun s => s.1) _ (hPIB t ht)).1).symm)
  have hin : ∀ x ∈ tsX, MA.ipA (D.parOf S v)
      (trJ S T v e (applyL S v x.2 (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v))))))
      ((tsW.map fun s => s.1 • trJ S T v e (applyL S v s.2 (B.JF (T v).base (f v)))).sum) =
      (tsW.map fun s => starRingEnd ℂ s.1 * MA.ipA (D.parOf S v)
        (trJ S T v e (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v)))))
        (trJ S T v e (adjL S v x.2 (applyL S v s.2 (B.JF (T v).base (f v)))))).sum := by
    intro x hx
    refine ((ipA_sum_right _ tsW (fun s => s.1) _ (fun s hs => (key t ht x hx s hs).2.1)).1).trans ?_
    exact congrArg List.sum (List.map_congr_left fun s hs =>
      congrArg (fun z => starRingEnd ℂ s.1 * z) (key t ht x hx s hs).1)
  have hin2 : ∀ s ∈ tsW, MA.ipA (D.parOf S v)
      (trJ S T v e (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v)))))
      ((tsX.map fun x => (starRingEnd ℂ x.1) • trJ S T v e (adjL S v x.2 (applyL S v s.2 (B.JF (T v).base (f v))))).sum) =
      (tsX.map fun x => x.1 * MA.ipA (D.parOf S v)
        (trJ S T v e (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v)))))
        (trJ S T v e (adjL S v x.2 (applyL S v s.2 (B.JF (T v).base (f v)))))).sum := by
    intro s hs
    refine ((ipA_sum_right _ tsX (fun x => starRingEnd ℂ x.1) _ (fun x hx => (key t ht x hx s hs).2.2)).1).trans ?_
    exact congrArg List.sum (List.map_congr_left fun x _ =>
      congrArg (fun z => z * _) (Complex.conj_conj x.1))
  have hL1 : (tsX.map fun x => x.1 * MA.ipA (D.parOf S v)
        (trJ S T v e (applyL S v x.2 (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v))))))
        ((tsW.map fun s => s.1 • trJ S T v e (applyL S v s.2 (B.JF (T v).base (f v)))).sum)) =
      tsX.map fun x => x.1 * (tsW.map fun s => starRingEnd ℂ s.1 * MA.ipA (D.parOf S v)
        (trJ S T v e (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v)))))
        (trJ S T v e (adjL S v x.2 (applyL S v s.2 (B.JF (T v).base (f v)))))).sum :=
    List.map_congr_left fun x hx => congrArg (fun z => x.1 * z) (hin x hx)
  have hR1 : (tsW.map fun s => starRingEnd ℂ s.1 * MA.ipA (D.parOf S v)
        (trJ S T v e (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v)))))
        ((tsX.map fun x => (starRingEnd ℂ x.1) • trJ S T v e (adjL S v x.2 (applyL S v s.2 (B.JF (T v).base (f v))))).sum)) =
      tsW.map fun s => starRingEnd ℂ s.1 * (tsX.map fun x => x.1 * MA.ipA (D.parOf S v)
        (trJ S T v e (mulG S T v φ (applyL S v t.2 (B.JF (T v).base (f v)))))
        (trJ S T v e (adjL S v x.2 (applyL S v s.2 (B.JF (T v).base (f v)))))).sum :=
    List.map_congr_left fun s hs => congrArg (fun z => starRingEnd ℂ s.1 * z) (hin2 s hs)
  refine (congrArg List.sum hL1).trans (Eq.trans ?_ (congrArg List.sum hR1).symm)
  simp only [list_mul_sum]
  rw [list_sum_comm]
  refine congrArg List.sum (List.map_congr_left fun s _ => congrArg List.sum (List.map_congr_left fun x _ => ?_))
  ring
end Formalism.FourierDecayAlt.P.CutMP.JA

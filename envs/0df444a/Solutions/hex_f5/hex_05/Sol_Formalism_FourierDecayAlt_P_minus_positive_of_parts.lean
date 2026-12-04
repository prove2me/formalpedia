-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.minus_positive_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:42:08.526402+00:00
-- url     : https://prove2.me/submissions/83674320-8a33-47b1-af8b-808244768668

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_67.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHeadV
import Definitions.hex_22.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeKeepsCharacter
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_68.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLMinusPosOfParts
import Theorems.hex_8d.hex_2f.Thm_P2M_Formalism_FourierDecayAlt_P_CutHL_MPos_dzb_congr__f0a4e3eb7c64
import Theorems.hex_2c.hex_70.Thm_P2M_Formalism_FourierDecayAlt_P_CutHL_MPos_dzb_smul__ee51013babd5
import Theorems.hex_44.hex_d0.Thm_Formalism_FourierDecayAlt_P_CutHL_MPos_map_AAv
import Theorems.hex_c4.hex_94.Thm_Formalism_FourierDecayAlt_P_CutHL_MPos_eventually_level_point_mem_open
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
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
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
import Theorems.hex_0e.hex_3b.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_posL
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_c2.hex_61.Thm_Formalism_FourierDecayAlt_P_G3_aux
import Theorems.hex_13.hex_83.Thm_Formalism_FourierDecayAlt_P_HeadLetterLemmas_derivative_keeps_character
import Theorems.hex_c6.hex_32.Thm_Formalism_FourierDecayAlt_P_HeadLetterLemmas_nL_glev0
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_07.hex_d2.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_x0_GV
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_b3.hex_22.Thm_Formalism_FourierDecayAlt_P_PBG_La_AAv
import Theorems.hex_af.hex_99.Thm_Formalism_FourierDecayAlt_P_PBG_La_rule
import Theorems.hex_19.hex_a8.Thm_Formalism_FourierDecayAlt_P_PBG_level_zero_derivation_relation
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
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
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_27.hex_86.Thm_Formalism_FourierDecayAlt_P_head_algebra_relations_vector
import Theorems.hex_fa.hex_28.Thm_Formalism_FourierDecayAlt_P_rule_of_eq
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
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
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutHL.MPos
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.Qx5
section aux
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end aux
private theorem minus_positive_of_parts_lemma {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Dm : Set (Mx k r)} (hD : IsOpen Dm) (p q : Fin (2 * r + k + 1)) (w : ↥(VS k r 0 Dm E)) {g : Mx k r}
    (hg : g ∈ Glev k r 0 ∩ Dm) :
    ((PBG.E0 hD p q w : VS k r 0 Dm E) : Mx k r → E) g = EH k r p q (w : Mx k r → E) g := by
  unfold PBG.E0 Eh hat
  rw [mkEnd_apply, cut_of_mem _ hg]
  have h1 : posL k r 0 (PBG.c0 p) = p := by ext; simp [posL, PBG.c0]
  have h2 : posL k r 0 (PBG.c0 q) = q := by ext; simp [posL, PBG.c0]
  rw [h1, h2]
private theorem minus_positive_of_parts_lemma_2 {k r : ℕ} {g : Mx k r} (hg : g ∈ B.GV k r) :
    g ∈ Glev k r 0 := by
  refine ⟨hg, ?_⟩
  intro a ha
  simp at ha
private theorem minus_positive_of_parts_lemma_3 {k r m : ℕ} (hm : m + 2 ≤ r) (z' : Fin (2 * r + k + 1) → ℂ)
    {B' M : Type} [Ring B'] [Algebra ℂ B'] [AddCommGroup M] [Module ℂ M] (S : Subalgebra ℂ B')
    (E0 : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → B')
    (hE : ∀ p q, E0 p q ∈ S) (hgl : GlRel E0) (La : B' →ₗ[ℂ] M)
    (hR : C3.RightRuleFn k r z' E0 La) (y : Fin r → Fin (2 * r + k + 1) → ℂ)
    (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (d ℓ : ℂ) (hW : W.det ≠ 0) (hd : d ≠ 0)
    (hS : ∀ (b : Fin (m + 1)) (x : B'), x ∈ S →
      La (E0 (esI k r ⟨↑b, by omega⟩) (esI k r ⟨m + 1, by omega⟩) * x) = (d * W⁻¹ b (Fin.last m)) • La x)
    (hy1 : ∀ (a : Fin (m + 1)) (q : Fin (2 * r + k + 1)),
      y ⟨↑a, by omega⟩ q = if h : r + k < ↑q ∧ 2 * r + k - ↑q < m + 1 then W a ⟨2 * r + k - ↑q, h.2⟩ else 0)
    (hy2 : ∀ (q : Fin (2 * r + k + 1)), y ⟨m + 1, by omega⟩ q = if ↑q = 2 * r + k - (m + 1) then d else 0) :
    (W.det * d)⁻¹ • La (C3.AAv k r E0 y (m + 2) hm ℓ) =
      W.det⁻¹ • La (C3.AAv k r E0 y (m + 1) (by omega) ℓ *
        ((algebraMap ℂ B') (ℓ + ↑(m + 1)) + E0 (esI k r ⟨m + 1, by omega⟩) (esI k r ⟨m + 1, by omega⟩))) -
      (d * W.det⁻¹) • La (C3.AAv k r E0 y m (by omega) ℓ) := by
  let E' : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → S := fun p q => ⟨E0 p q, hE p q⟩
  let La' : S →ₗ[ℂ] M := La.comp S.val.toLinearMap
  have hgl' : GlRel E' := by
    intro a b c e
    apply Subtype.ext
    have := hgl a b c e
    simp only [E', Subalgebra.coe_sub, Subalgebra.coe_mul]
    rw [this]
    split_ifs <;> simp
  have hR' : C3.RightRuleFn k r z' E' La' := by
    intro x p q hpq
    exact hR (x : B') p q hpq
  have key := head_algebra_relations_vector S M k r m hm z' E' La' y W d ℓ hgl' hR' hW hd
    (fun b x => hS b (x : B') x.2) hy1 hy2
  have hmap : ∀ n (hn : n ≤ r), (S.val (C3.AAv k r E' y n hn ℓ)) = C3.AAv k r E0 y n hn ℓ := fun n hn =>
    map_AAv S.val k r E' y n hn ℓ
  simp only [La', LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, map_add, AlgHom.commutes] at key
  rw [hmap, hmap, hmap] at key
  rw [map_add (algebraMap ℂ B')]
  exact key
end Formalism.FourierDecayAlt.P.CutHL.MPos
end
end

set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL Formalism.FourierDecayAlt.P.CutHL.MPos
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.Qx5
namespace Formalism.FourierDecayAlt.P.CutHL.MPos
namespace _root_.Formalism.FourierDecayAlt.P
theorem _root_.solution : MinusPosOfParts := by
  intro hNf hDm hStar hTor hFr k r j hj z z' E _ _ Dm Φ Z γ τ hj1 hH Y
  obtain ⟨hz, hz', hDo, hDsub, ⟨hsm, hright, hleft⟩, hZ, hτ, hγ, hx⟩ := hH
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  unfold Eq3
  have hG : ∀ τ', τ' ≠ 0 → x0 k r (m + 1) hj Z τ' γ ∈ Dm → x0 k r (m + 1) hj Z τ' γ ∈ Glev k r 0 ∩ Dm :=
    fun τ' h1 h2 => ⟨minus_positive_of_parts_lemma_2 (x0_GV hj hZ h1 hγ), h2⟩
  have hv : ∀ (n : ℕ) (hn : n ≤ r) (e : Fin 2) (g : Mx k r), ¬ (e = 1 ∧ n = 0) →
      D.vLet k r z z' n hn (false, Y) e Φ g = ((starRingEnd ℂ) (Dmin k r z z' g ⟨n, by omega⟩))⁻¹ •
        C3.AAvop k r (n - e) (by omega) ((Y : ℂ) - ((2 * r + k : ℕ) : ℂ) / 2) Φ g := by
    intro n hn e g hne
    simp only [D.vLet, if_neg hne]
    rfl
  set ℓ : ℂ := (Y : ℂ) - ((2 * r + k : ℕ) : ℂ) / 2 with hℓ
  set x := x0 k r (m + 1) hj Z τ γ with hxd
  have hxG := hG τ hτ hx
  set La := PBG.La hDo Φ hsm x with hLad
  have hLa : ∀ n (hn : n ≤ r), C3.AAvop k r n hn ℓ Φ x = La (C3.AAv k r (PBG.E0 hDo) (PBG.y0 x) n hn ℓ) :=
    fun n hn => (PBG.La_AAv hDo Φ hsm x hxG n hn ℓ).symm
  obtain ⟨hD1, hD2⟩ := hDm k r (m + 1) hj z z' Z τ γ hZ hτ hγ
  set W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Zᴴᵀ with hWd
  set d : ℂ := (starRingEnd ℂ) τ with hdd
  have hWdet : W.det = (starRingEnd ℂ) Z.det := by
    rw [hWd, Matrix.det_transpose, Matrix.det_conjTranspose]
    rfl
  have E1 : D.vLet k r z z' (m + 1 + 1) hj (false, Y) 0 Φ x =
      (W.det * d)⁻¹ • La (C3.AAv k r (PBG.E0 hDo) (PBG.y0 x) (m + 2) hj ℓ) := by
    rw [hv _ _ _ _ (by simp), hD2, map_mul, ← hWdet, ← hLa]
    congr 1
  have E2 : D.vLet k r z z' (m + 1) (by omega) (false, Y) 0 Φ x =
      W.det⁻¹ • La (C3.AAv k r (PBG.E0 hDo) (PBG.y0 x) (m + 1) (by omega) ℓ) := by
    rw [hv _ _ _ _ (by simp), hD1, ← hWdet, ← hLa]
    congr 1
  have E3 : D.vLet k r z z' (m + 1) (by omega) (false, Y) 1 Φ x =
      W.det⁻¹ • La (C3.AAv k r (PBG.E0 hDo) (PBG.y0 x) m (by omega) ℓ) := by
    rw [hv _ _ _ _ (by simp), hD1, ← hWdet, ← hLa]
    congr 1
  have hv0 : ∀ g, D.vLet k r z z' (m + 1) (by omega) (false, Y) 0 Φ g =
      ((starRingEnd ℂ) (Dmin k r z z' g ⟨m + 1, by omega⟩))⁻¹ • C3.AAvop k r (m + 1) (by omega) ℓ Φ g := by
    intro g
    rw [hv _ _ _ _ (by simp)]
    congr 1
  set X := C3.AAv k r (PBG.E0 (E := E) hDo) (PBG.y0 x) (m + 1) (by omega) ℓ with hXd
  set Ψ0 : Mx k r → E := ((X (PBG.vK hDo Φ hsm) : VS k r 0 Dm E) : Mx k r → E) with hΨ0
  have hev : (fun τ' => D.vLet k r z z' (m + 1) (by omega) (false, Y) 0 Φ (x0 k r (m + 1) hj Z τ' γ)) =ᶠ[𝓝 τ]
      (fun τ' => W.det⁻¹ • Ψ0 (x0 k r (m + 1) hj Z τ' γ)) := by
    filter_upwards [eventually_level_point_mem_open hj hZ hτ γ hDo hx] with τ' hτ'
    obtain ⟨h1, h2⟩ := hτ'
    obtain ⟨hD1', -⟩ := hDm k r (m + 1) hj z z' Z τ' γ hZ h1 hγ
    rw [hv0, hD1', ← hWdet, ← PBG.La_AAv hDo Φ hsm _ (hG τ' h1 h2),
      (hFr _ k r (m + 1) hj (PBG.E0 hDo) Z τ τ' ℓ γ (PBG.level_zero_derivation_relation hDo) hZ hτ h1 hγ).1]
    rfl
  have hΨsm : SmoothLev k r 0 Dm Ψ0 := (X (PBG.vK hDo Φ hsm)).2.1
  have hT := hTor E k r (m + 1) hj Dm Ψ0 Z τ γ hDo hΨsm hZ hτ hγ hx
  set Ejj := PBG.E0 (E := E) hDo (esI k r ⟨m + 1, by omega⟩) (esI k r ⟨m + 1, by omega⟩) with hEjj
  have hLaE : La (Ejj * X) = EH k r (esI k r ⟨m + 1, by omega⟩) (esI k r ⟨m + 1, by omega⟩) Ψ0 x := by
    rw [← minus_positive_of_parts_lemma hDo _ _ _ hxG]
    rfl
  have hcomm : Ejj * X = X * Ejj :=
    (hFr _ k r (m + 1) hj (PBG.E0 hDo) Z τ τ ℓ γ (PBG.level_zero_derivation_relation hDo) hZ hτ hτ hγ).2
  have E4 : d • PBP.dzb (fun τ' => D.vLet k r z z' (m + 1) (by omega) (false, Y) 0 Φ
      (x0 k r (m + 1) hj Z τ' γ)) τ = -(W.det⁻¹ • La (X * Ejj)) := by
    rw [dzb_congr' hev, dzb_smul', smul_comm, ← hcomm, hLaE, hT, smul_neg, neg_neg]
  have hrule : ∀ g ∈ Glev k r 0 ∩ Dm, ∀ (p q : Fin (2 * r + k + 1)), C3.InNp k r p q →
      EH k r p q Φ g = C3.dpsiP k r z' p q • Φ g :=
    fun g hg p q h => rule_of_eq E k r z' Φ g hz' (fun n hn => (hright g hg n hn).2) p q h
  have hR := PBG.La_rule hDo z' Φ hsm hrule x
  obtain ⟨S, hSm⟩ : ∃ S : Subalgebra ℂ (Module.End ℂ (VS k r 0 Dm E)), ∀ T, T ∈ S ↔
      ∀ w : VS k r 0 Dm E, (∀ g ∈ Glev k r 0 ∩ Dm, ∀ a : Fin (m + 1) → ℂ,
        (w : Mx k r → E) (nL k r (m + 1) hj a * g) = psi k r z cStd (nL k r (m + 1) hj a) • (w : Mx k r → E) g) →
      (∀ g ∈ Glev k r 0 ∩ Dm, ∀ a : Fin (m + 1) → ℂ,
        ((T w : VS k r 0 Dm E) : Mx k r → E) (nL k r (m + 1) hj a * g) =
          psi k r z cStd (nL k r (m + 1) hj a) • ((T w : VS k r 0 Dm E) : Mx k r → E) g) :=
    ⟨{ carrier := {T | ∀ w : VS k r 0 Dm E, (∀ g ∈ Glev k r 0 ∩ Dm, ∀ a : Fin (m + 1) → ℂ,
          (w : Mx k r → E) (nL k r (m + 1) hj a * g) = psi k r z cStd (nL k r (m + 1) hj a) • (w : Mx k r → E) g) →
        (∀ g ∈ Glev k r 0 ∩ Dm, ∀ a : Fin (m + 1) → ℂ,
          ((T w : VS k r 0 Dm E) : Mx k r → E) (nL k r (m + 1) hj a * g) =
            psi k r z cStd (nL k r (m + 1) hj a) • ((T w : VS k r 0 Dm E) : Mx k r → E) g)}
       mul_mem' := fun {T₁ T₂} h₁ h₂ w hw => h₁ _ (h₂ w hw)
       add_mem' := fun {T₁ T₂} h₁ h₂ w hw g hg a => by
         simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, smul_add]
         rw [h₁ w hw g hg a, h₂ w hw g hg a]
       algebraMap_mem' := fun c w hw g hg a => by
         simp only [Module.algebraMap_end_apply, Submodule.coe_smul, Pi.smul_apply]
         rw [hw g hg a, smul_comm] }, fun _ => Iff.rfl⟩
  have hE : ∀ p q, PBG.E0 (E := E) hDo p q ∈ S := by
    intro p q
    rw [hSm]
    intro w hw
    exact HeadLetterLemmas.derivative_keeps_character hj z hDo (fun g hg a => (hleft g hg a).1) p q w hw
  have hK : ∀ g ∈ Glev k r 0 ∩ Dm, ∀ a : Fin (m + 1) → ℂ,
      ((PBG.vK hDo Φ hsm : VS k r 0 Dm E) : Mx k r → E) (nL k r (m + 1) hj a * g) =
        psi k r z cStd (nL k r (m + 1) hj a) • ((PBG.vK hDo Φ hsm : VS k r 0 Dm E) : Mx k r → E) g := by
    intro g hg a
    have hg' : nL k r (m + 1) hj a * g ∈ Glev k r 0 ∩ Dm :=
      ⟨Glev_mul (HeadLetterLemmas.nL_glev0 hj a) hg.1, (hleft g hg a).1⟩
    show cut k r 0 Dm Φ _ = _ • cut k r 0 Dm Φ _
    rw [cut_of_mem _ hg', cut_of_mem _ hg]
    exact (hleft g hg a).2
  have hSt : ∀ (b : Fin (m + 1)) (T : Module.End ℂ (VS k r 0 Dm E)), T ∈ S →
      La (PBG.E0 hDo (esI k r ⟨↑b, by omega⟩) (esI k r ⟨m + 1, by omega⟩) * T) = (d * W⁻¹ b (Fin.last m)) • La T := by
    intro b T hT
    have hTK := (hSm T).1 hT _ hK
    have hΨ : SmoothLev k r 0 Dm ((T (PBG.vK hDo Φ hsm) : VS k r 0 Dm E) : Mx k r → E) :=
      (T (PBG.vK hDo Φ hsm)).2.1
    have h1 := hStar E k r (m + 1) hj z Dm ((T (PBG.vK hDo Φ hsm) : VS k r 0 Dm E) : Mx k r → E) Z τ γ hj1 hz hDo
      hΨ hZ hτ hγ hx (fun a => hTK x hxG a) b
    have h2 : La (PBG.E0 hDo (esI k r ⟨↑b, by omega⟩) (esI k r ⟨m + 1, by omega⟩) * T) =
        EH k r (esI k r ⟨↑b, by omega⟩) (esI k r ⟨m + 1, by omega⟩)
          ((T (PBG.vK hDo Φ hsm) : VS k r 0 Dm E) : Mx k r → E) x := by
      rw [← minus_positive_of_parts_lemma hDo _ _ _ hxG]
      rfl
    have hWi : W⁻¹ b (Fin.last m) = (starRingEnd ℂ) (Z⁻¹ b (Fin.last m)) := by
      rw [hWd, ← Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_nonsing_inv]
      rfl
    rw [h2, h1, hWi]
    rfl
  have hN := (hNf k r (m + 1) hj Z τ γ hZ hτ hγ).2
  have hy1 : ∀ (a : Fin (m + 1)) (q : Fin (2 * r + k + 1)),
      PBG.y0 x ⟨↑a, by omega⟩ q = if h : r + k < ↑q ∧ 2 * r + k - ↑q < m + 1 then W a ⟨2 * r + k - ↑q, h.2⟩ else 0 := by
    intro a q
    rw [hN ⟨↑a, by omega⟩ q (by simp)]
    by_cases h : r + k < ↑q ∧ 2 * r + k - ↑q < m + 1
    · rw [dif_pos h, if_pos ⟨h.1, by omega⟩]
      simp only [C3.Zb, dif_pos a.2, dif_pos h.2, hWd]
      rfl
    · rw [dif_neg h]
      split_ifs with h'
      · have hb : 2 * r + k - ↑q = m + 1 := by omega
        simp only [C3.Zb, dif_pos a.2, hb, lt_irrefl, dif_neg (not_false), star_zero]
      · rfl
  have hy2 : ∀ q : Fin (2 * r + k + 1),
      PBG.y0 x ⟨m + 1, by omega⟩ q = if ↑q = 2 * r + k - (m + 1) then d else 0 := by
    intro q
    rw [hN ⟨m + 1, by omega⟩ q (by simp)]
    by_cases hq : (q : ℕ) = 2 * r + k - (m + 1)
    · rw [if_pos hq, if_pos ⟨by omega, by omega⟩]
      have hb : 2 * r + k - ↑q = m + 1 := by omega
      simp [C3.Zb, hb, hdd]
    · rw [if_neg hq]
      split_ifs with h'
      · have hb : 2 * r + k - ↑q < m + 1 := by omega
        simp only [C3.Zb, lt_irrefl, dif_neg (not_false)]
        rw [if_neg (by omega), star_zero]
      · rfl
  have hWne : W.det ≠ 0 := by rw [hWdet]; exact (map_ne_zero _).mpr hZ
  have hdne : d ≠ 0 := (map_ne_zero _).mpr hτ
  have key := minus_positive_of_parts_lemma_3 hj z' S (PBG.E0 hDo) hE (PBG.level_zero_derivation_relation hDo) La hR (PBG.y0 x) W d ℓ
    hWne hdne hSt hy1 hy2
  have hc : ℓ + ((m + 1 : ℕ) : ℂ) = (Y : ℂ) - levelZeroKernel k r (m + 1) := by
    simp only [hℓ, levelZeroKernel]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [E1, E2, E3, E4, key, mul_add, map_add, ← Algebra.commutes, ← Algebra.smul_def, map_smul, hc]
  module
end _root_.Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P.CutHL.MPos

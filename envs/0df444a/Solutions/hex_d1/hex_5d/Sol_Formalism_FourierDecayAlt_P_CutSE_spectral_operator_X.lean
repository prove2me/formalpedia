-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.spectral_operator_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:09:21.931133+00:00
-- url     : https://prove2.me/submissions/8c1e3569-ca78-40b1-9819-4d70ca41d22b

import Definitions.hex_b3.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpR
import Definitions.hex_a8.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutoffIteratedFDerivBounded
import Definitions.hex_59.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HsVecApply
import Definitions.hex_d5.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XFibreOfParts
import Definitions.hex_53.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellValues
import Definitions.hex_a5.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvMulVecOfFixedVector
import Definitions.hex_d7.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliVectorFrame
import Definitions.hex_5f.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliVectorEquivariance
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_bf.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfFunctions
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_e6.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpX
import Theorems.hex_40.hex_37.Thm_Formalism_FourierDecayAlt_P_CutSE_OpX_ubl_smulC
import Theorems.hex_31.hex_c9.Thm_Formalism_FourierDecayAlt_P_CutSE_OpX_ubl_sumRange
import Theorems.hex_a5.hex_94.Thm_Formalism_FourierDecayAlt_P_CutSE_OpX_opAt_aeval
import Theorems.hex_9c.hex_19.Thm_Formalism_FourierDecayAlt_P_CutSE_OpX_aeval_intertwine
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_af.hex_0a.Thm_CCRuleCW_dLR_eq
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
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_03.hex_49.Thm_Formalism_FourierDecayAlt_P_A6x9_hb2
import Theorems.hex_11.hex_57.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_clm
import Theorems.hex_05.hex_d8.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_coefP
import Theorems.hex_5f.hex_da.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_mono
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_db.hex_59.Thm_Formalism_FourierDecayAlt_P_B4_dLR_eq
import Theorems.hex_99.hex_51.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_ge_one
import Theorems.hex_84.hex_72.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_len_LR
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_b2.hex_f2.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hpow
import Theorems.hex_27.hex_5f.Thm_Formalism_FourierDecayAlt_P_HilbertSchmidtVectorization_adjH_spec
import Theorems.hex_fc.hex_eb.Thm_Formalism_FourierDecayAlt_P_JCx1_needs_gf_sgs
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_03.hex_4f.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_adjR
import Theorems.hex_2e.hex_1a.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_adjR
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_a7.hex_a4.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_cbi
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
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
import Theorems.hex_a8.hex_2c.Thm_Formalism_FourierDecayAlt_P_TLB_act_cbi
import Theorems.hex_1e.hex_22.Thm_Formalism_FourierDecayAlt_P_TLB_act_ci
import Theorems.hex_57.hex_2c.Thm_Formalism_FourierDecayAlt_P_TLB_act_fn
import Theorems.hex_11.hex_bd.Thm_Formalism_FourierDecayAlt_P_TLB_mulAt_mul
import Theorems.hex_17.hex_e9.Thm_Formalism_FourierDecayAlt_P_TLB_mulAt_ofFn
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_8c.hex_ad.Thm_Formalism_FourierDecayAlt_P_WordLiftInduction_word
import Theorems.hex_a5.hex_00.Thm_Formalism_FourierDecayAlt_P_actual_algebra_facts
import Theorems.hex_29.hex_7d.Thm_Formalism_FourierDecayAlt_P_big_cell_values
import Theorems.hex_7b.hex_7a.Thm_Formalism_FourierDecayAlt_P_capelli_vector_equivariance
import Theorems.hex_57.hex_39.Thm_Formalism_FourierDecayAlt_P_capelli_vector_frame
import Theorems.hex_d1.hex_38.Thm_Formalism_FourierDecayAlt_P_gram_function_last_minor
import Theorems.hex_bf.hex_eb.Thm_Formalism_FourierDecayAlt_P_omega_polynomial_facts
import Theorems.hex_65.hex_51.Thm_Formalism_FourierDecayAlt_P_x_fibre_of_parts
import Theorems.hex_a4.hex_51.Thm_Formalism_FourierDecayAlt_TL_PT_coef
import Theorems.hex_28.hex_0b.Thm_Formalism_FourierDecayAlt_TL_PT_congr
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_dc.hex_bd.Thm_PI_PolynomialProperness_GN_gN_ge_one
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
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



set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
open OpX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.AdmissibleLieWords PI.UnitaryCorollaryDerivatives.CRH
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution : RDSOpX := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr Y hYi
  subst hz hz' hπ hπ'
  obtain ⟨B0, -, hxf⟩ := x_fibre_of_parts big_cell_values omega_polynomial_facts capelli_vector_frame
    capelli_vector_equivariance Wp Wq P D X
  obtain ⟨hfb, hfeq, hfrad⟩ := hxf Y
  obtain ⟨-, -, hpoly⟩ := actual_algebra_facts Wp Wq P D.z D.z' D.π D.π' X μ L st l0 hD
  obtain ⟨q, hq⟩ := hpoly Y hYi
  obtain ⟨-, -, hL, hQQ, -, -, -, hst⟩ := hD
  set s : ℂ := M.sgn P l0 with hs
  set xf : B.Mat P.k P.r → C6.EndH Wp Wq := TL.xFib D B0 (Y + ((P.k : ℂ) - 2) / 2) with hxfdef
  set cf : B.Mat P.k P.r → C6.EndH Wp Wq := fun g =>
    ((Gf P.k P.r D.z D.z' g : ℝ) : ℂ)⁻¹ • Polynomial.aeval (s • xf g) q with hcf
  let T0 : B.DTerm P.k P.r Wp Wq :=
    { coef := cf
      coefAdj := fun g => HilbertSchmidtVectorization.adjH (cf g)
      word := []
      word_lie := fun X hX => by simp at hX
      adj_id := fun g A B' => HilbertSchmidtVectorization.adjH_spec (cf g) A B' }

  let fib : Fin 1 → B.Mat P.k P.r → C6.EndH Wp Wq := fun _ => xf
  have hfib : ∀ j, C6.FibBound D (fib j) := fun _ => hfb
  have hP1 : U.IsPolyDeg 0 (fun _ : B.Mat P.k P.r => (1 : ℂ)) := ⟨MvPolynomial.C 1, by simp, fun g => by simp⟩
  have hsum : cf = fun g => ∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i * s ^ i) •
      (((fun _ : B.Mat P.k P.r => (1 : ℂ)) g * C6.monoM D 0 0 1 g) •
        C6.Epart fib (List.replicate i ((0 : Fin 1), ([] : List (B.Mat P.k P.r)))) g) := by
    funext g
    simp only [hcf]
    rw [Polynomial.aeval_eq_sum_range, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm : C6.monoM D 0 0 1 g = (((Gf P.k P.r D.z D.z' g : ℝ) : ℂ))⁻¹ := by simp [C6.monoM]
    have he : C6.Epart fib (List.replicate i ((0 : Fin 1), ([] : List (B.Mat P.k P.r)))) g = xf g ^ i := by
      simp [C6.Epart, B.Rw, List.map_replicate, List.prod_replicate, fib]
    rw [hm, he, smul_pow, smul_smul, smul_smul, smul_smul, one_mul]
    congr 1
    ring
  have hU : ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
      UBL cf {g | g ∈ B.GV P.k P.r ∧ ε ≤ Gf P.k P.r D.z D.z' g} n 0 (3 * (P.r + 1)) := by
    intro ε hε n
    set S : Set (B.Mat P.k P.r) := {g | g ∈ B.GV P.k P.r ∧ ε ≤ Gf P.k P.r D.z D.z' g} with hSdef
    have hSG : S ⊆ B.GV P.k P.r := fun g hg => hg.1
    set c₀ : ℝ := min ε (ε ^ 2) with hc₀
    have hc₀p : 0 < c₀ := lt_min hε (by positivity)
    have hSD : ∀ g ∈ S, ∀ l, (l ∈ (∅ : Finset (Fin (P.r + 2))) ∨ l = Fin.last (P.r + 1)) →
        c₀ ≤ Complex.normSq (Dmin P.k P.r D.z D.z' g l) := by
      intro g hg l hl
      rcases hl with hl | rfl
      · simp at hl
      · have := Formalism.FourierDecayAlt.P.gram_function_last_minor P.k P.r D.z D.z' D.T_pos.le D.T'_pos.le g ε hg.2
        exact (min_le_left _ _).trans this
    have hSGf : ∀ g ∈ S, c₀ ≤ Complex.normSq ((Gf P.k P.r D.z D.z' g : ℝ) : ℂ) := by
      intro g hg
      rw [Complex.normSq_ofReal]
      have h1 := hg.2
      have : ε ^ 2 ≤ Gf P.k P.r D.z D.z' g * Gf P.k P.r D.z D.z' g := by nlinarith
      exact (min_le_right _ _).trans this
    rw [hsum]
    refine ubl_sumRange hSG (fun i => ubl_smulC _ hSG ?_) _
    have hes : ∀ e ∈ List.replicate i ((0 : Fin 1), ([] : List (B.Mat P.k P.r))), ∀ X ∈ e.2, B.inLie P.k P.r X := by
      intro e he X hX
      rw [List.mem_replicate] at he
      rw [he.2] at hX
      simp at hX
    have h := Formalism.FourierDecayAlt.P.AdmissibleLieWords.ubl_coefP D fib hfib ∅ (fun _ => (1 : ℂ)) (0 : Fin (P.r + 2) → ℕ)
      (0 : Fin (P.r + 2) → ℕ) 1 (List.replicate i ((0 : Fin 1), ([] : List (B.Mat P.k P.r)))) hP1
      (fun _ _ _ => ⟨rfl, rfl⟩) hes hε (fun g hg => hg) hc₀p hSD hSGf n
    exact ubl_mono hSG h (by simp) le_rfl
  have hUa : ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
      UBL (fun g => HilbertSchmidtVectorization.adjH (cf g)) {g | g ∈ B.GV P.k P.r ∧ ε ≤ Gf P.k P.r D.z D.z' g} n 0 (3 * (P.r + 1)) :=
    fun ε hε n => ubl_clm HilbertSchmidtVectorization.adjR (fun g hg => hg.1) (hU ε hε n)
  have hck : ∀ f : B.Mat P.k P.r → C6.EndH Wp Wq,
      (∀ ε : ℝ, 0 < ε → ∀ n : ℕ, UBL f {g | g ∈ B.GV P.k P.r ∧ ε ≤ Gf P.k P.r D.z D.z' g} n 0 (3 * (P.r + 1))) →
      B.CkOn ⊤ (B.GPos D) f := by
    intro f hf g₀ hg₀
    obtain ⟨-, hl⟩ := hf _ hg₀.2 0
    obtain ⟨f', hf', V, hV, hgV, hff⟩ := hl g₀ ⟨hg₀.1, le_rfl⟩
    exact ⟨V, f', hV, hgV, hf'.contDiffOn, fun g hg hgG => hff g hgG hg⟩
  refine ⟨T0, ⟨rfl, hck cf hU, hck _ hUa, ?_, ?_⟩, ?_⟩
  ·
    intro p hp g hg A
    have hgd : g ∈ C6.domL D ∅ := ⟨hg.1, hg.2, fun l hl => by simp at hl⟩
    set φ : (Wq →L[ℂ] Wp) → (Wq →L[ℂ] Wp) := fun J =>
      (D.π (Matrix.of p.1.1)).comp (J.comp (D.π' (Matrix.of p.2.1)⁻¹)) with hφ
    have hφa : ∀ A B', φ (A + B') = φ A + φ B' := fun A B' => by
      simp only [hφ, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    have hφs : ∀ (c : ℂ) A, φ (c • A) = c • φ A := fun c A => by
      simp only [hφ, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    have hint : ∀ J, (s • xf g) (φ J) = φ ((s • xf (B.sgs p g)) J) := fun J => by
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hφs]
      exact congrArg (s • ·) (hfeq p hp g hgd J)
    have h2 := aeval_intertwine φ hφa hφs hint q A
    show cf g (φ A) = φ (cf (B.sgs p g) A)
    simp only [hcf, ContinuousLinearMap.smul_apply]
    rw [h2, hφs, Formalism.FourierDecayAlt.P.JCx1.needs.gf_sgs D hp g]
  ·
    intro ε hε m
    obtain ⟨⟨C1, hC1, hb1⟩, -⟩ := hU ε hε m
    obtain ⟨⟨C2, hC2, hb2⟩, -⟩ := hUa ε hε m
    refine ⟨max C1 C2, ((3 * (P.r + 1) * m : ℕ) : ℝ), by positivity, fun u v hu hv hl g hg hgε => ?_⟩
    have hw : admitted m (wL u ++ wR v) := ⟨u, v, hu, hv, hl, rfl⟩
    have hS : g ∈ {g | g ∈ B.GV P.k P.r ∧ ε ≤ Gf P.k P.r D.z D.z' g} := ⟨hg, hgε⟩
    have hg1 := gN_ge_one hg
    have hpow : B.gN g ^ (0 + 3 * (P.r + 1) * (wL u ++ wR v).length) ≤ B.gN g ^ ((3 * (P.r + 1) * m : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      apply pow_le_pow_right₀ hg1
      rw [len_LR]
      have := Nat.mul_le_mul_left (3 * (P.r + 1)) hl
      omega
    have hpos : 0 ≤ B.gN g ^ (0 + 3 * (P.r + 1) * (wL u ++ wR v).length) := by positivity
    constructor
    · show ‖B.dLR u v cf g‖ ≤ _
      rw [dLR_eq]
      calc _ ≤ C1 * B.gN g ^ (0 + 3 * (P.r + 1) * (wL u ++ wR v).length) := hb1 _ hw g hS
        _ ≤ max C1 C2 * B.gN g ^ ((3 * (P.r + 1) * m : ℕ) : ℝ) :=
          mul_le_mul (le_max_left _ _) hpow hpos (le_trans hC1 (le_max_left _ _))
    · show ‖B.dLR u v (fun g => HilbertSchmidtVectorization.adjH (cf g)) g‖ ≤ _
      rw [dLR_eq]
      calc _ ≤ C2 * B.gN g ^ (0 + 3 * (P.r + 1) * (wL u ++ wR v).length) := hb2 _ hw g hS
        _ ≤ max C1 C2 * B.gN g ^ ((3 * (P.r + 1) * m : ℕ) : ℝ) :=
          mul_le_mul (le_max_right _ _) hpow hpos (le_trans hC2 (le_max_right _ _))
  ·
    intro Ψ x hx
    set g : B.Mat P.k P.r := wCell P.k P.r (Fin.last P.r) x.1 * x.2 with hgdef
    have hcell := big_cell_values P.k P.r Wp Wq D
    have hGGpos : (0 : ℝ) < GGl P.k P.r D.z D.z' x.2 := hx.2.2
    have hGGi : Formalism.FourierDecayAlt.P.TLB.MulAt x L.GGi.1 ((GGl P.k P.r D.z D.z' x.2 : ℂ))⁻¹ := by
      rw [hL.2.2.2.2.2.2.2.2.2.2.2.1]; exact Formalism.FourierDecayAlt.P.TLB.act_fn X x hx 5
    have hDri : Formalism.FourierDecayAlt.P.TLB.MulAt x L.Dri.1 (∏ a, (x.1 a)⁻¹) :=
      Formalism.FourierDecayAlt.P.TLB.mulAt_ofFn L.ci _ fun l => Formalism.FourierDecayAlt.P.TLB.act_ci X L hL x l
    have hDrbi : Formalism.FourierDecayAlt.P.TLB.MulAt x L.Drbi.1 (∏ a, (star (x.1 a))⁻¹) :=
      Formalism.FourierDecayAlt.P.TLB.mulAt_ofFn L.cbi _ fun l => Formalism.FourierDecayAlt.P.TLB.act_cbi X L hL x l
    have hGi : Formalism.FourierDecayAlt.P.TLB.MulAt x (GiR L).1 (((Gf P.k P.r D.z D.z' g : ℝ) : ℂ))⁻¹ := by
      rw [hgdef, (hcell x hx).2.2.2, Complex.ofReal_mul, ← Complex.mul_conj, mul_inv, mul_inv,
        ← Finset.prod_inv_distrib, map_prod, ← Finset.prod_inv_distrib]
      exact Formalism.FourierDecayAlt.P.TLB.mulAt_mul (Formalism.FourierDecayAlt.P.TLB.mulAt_mul hDri hDrbi) hGGi
    have hX : OpAt x (st.x Y).1 (s • xf g) := by
      intro Φ
      have e1 : st.x Y = L.GGi * st.QQ Y 1 1 := by rw [hst.tau Y, ← mul_assoc, L.GGi_GG, one_mul]
      rw [e1, hQQ Y]
      show (L.GGi.1 ((s • X.QQ Y 1 1).1 Φ) : Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 = _
      rw [hGGi]
      have e3 : (s • X.QQ Y 1 1).1 Φ = s • X.t Y 1 1 Φ := by
        rw [Algebra.smul_def]
        rfl
      rw [e3, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, hfrad Φ x hx, ContinuousLinearMap.smul_apply,
        smul_smul, smul_smul]
      have hne : ((GGl P.k P.r D.z D.z' x.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hGGpos.ne'
      congr 1
      field_simp
    have hXi : OpAt x (st.xi Y).1 (Polynomial.aeval (s • xf g) q) := by
      rw [hq]; exact opAt_aeval hX q
    show (((GiR L).1 ((st.xi Y).1 Ψ) : RadSp P.k P.r D.z D.z' D.π D.π') : Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 =
      cf g ((Ψ : Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2)
    rw [hGi, hXi]
    rfl
end Formalism.FourierDecayAlt.P.CutSE

-- Prove2me | solution 2 for GlobalTheory.LatticeGerm.germAtPD_of_cptCoef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:49:41.892453+00:00
-- url     : https://prove2.me/submissions/3a050386-9680-405b-971e-6c43f1c91f8f

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_6d.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateBound
import Definitions.hex_d0.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormsJointContinuity
import Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Definitions.hex_25.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialExhaustion
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_dc.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX_UwTop
import Definitions.hex_2c.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStep
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_d0.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralBoundOfParts
import Definitions.hex_08.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeSumOfCompactCoefficientPositivity
import Theorems.hex_01.hex_e1.Thm_GlobalTheory_LatticeGerm_inv_sqrt_pi_pow
import Theorems.hex_ad.hex_8d.Thm_GlobalTheory_LatticeGerm_psi_cStd
import Theorems.hex_d6.hex_b0.Thm_GlobalTheory_LatticeGerm_rate_low
import Theorems.hex_c2.hex_31.Thm_GlobalTheory_LatticeGerm_rate_top
import Theorems.hex_f3.hex_4f.Thm_GlobalTheory_LatticeGerm_np_psd
import Theorems.hex_d3.hex_0e.Thm_GlobalTheory_LatticeGerm_np_cont
import Theorems.hex_36.hex_5c.Thm_GlobalTheory_LatticeGerm_np_integral
import Theorems.hex_ff.hex_01.Thm_GlobalTheory_LatticeGerm_exists_pd_of_germData
import Theorems.hex_da.hex_9c.Thm_GlobalTheory_LatticeGerm_pdDual_smul
import Theorems.hex_7f.hex_46.Thm_GlobalTheory_LatticeGerm_btOf_stronglyMeasurable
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
import Theorems.hex_58.hex_1b.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_pow
import Theorems.hex_77.hex_5c.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_pow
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
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_e5.hex_64.Thm_Formalism_FourierDecayAlt_P_GermFibreKernels_bz_btOf
import Theorems.hex_5f.hex_3c.Thm_Formalism_FourierDecayAlt_P_GermFibreKernels_inner_real_smul_smul
import Theorems.hex_f8.hex_79.Thm_Formalism_FourierDecayAlt_P_GermFibreKernels_kolmogorov
import Theorems.hex_b4.hex_e4.Thm_Formalism_FourierDecayAlt_P_GermFibreKernels_measurableSet_ne_zero
import Theorems.hex_27.hex_a4.Thm_Formalism_FourierDecayAlt_P_GermFibreKernels_vec_continuousOn
import Theorems.hex_39.hex_34.Thm_Formalism_FourierDecayAlt_P_GermRealisation_ae_ne_zero
import Theorems.hex_b2.hex_6c.Thm_Formalism_FourierDecayAlt_P_GermRealisation_integral_inner_self_eq
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_55.hex_c6.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_isLocPt_app
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_6a.hex_6a.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_pow
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_69.hex_41.Thm_Formalism_FourierDecayAlt_P_PBB_K8_ae_ne_zero
import Theorems.hex_3c.hex_e4.Thm_Formalism_FourierDecayAlt_P_PBI_isLocPt_app
import Theorems.hex_c4.hex_59.Thm_Formalism_FourierDecayAlt_P_PBK_GermD_germLoc_tail
import Theorems.hex_a1.hex_67.Thm_Formalism_FourierDecayAlt_P_PBK_integral_norm_cvec_sq
import Theorems.hex_9d.hex_08.Thm_Formalism_FourierDecayAlt_P_PBK_memLp_cvec
import Theorems.hex_00.hex_72.Thm_Formalism_FourierDecayAlt_P_PBM_isLocPt_app
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_74.hex_3a.Thm_Formalism_FourierDecayAlt_P_RootChangeOfVariables_ae_ne_zero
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
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_6c.hex_82.Thm_Formalism_FourierDecayAlt_P_TBBx1_ae_ne_zero
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono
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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.LatticeGerm
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace GlobalTheory.LatticeGerm
theorem _root_.solution (hA : P5.ThmPActualCpt) (p : KB.Pl P Wp Wq) {nn : ℝ → ℝ} (hnn : ∀ y, 0 < nn y)
    {F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (hF : KB.CptCoef p.T.base F) {Cb : ℝ}
    (hCb : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) (Y : Finset ℝ) (K N : ℕ) : CutBP.GermAtPD p nn F Y K N := by
  intro b s hb hs hbs h hh w hw hN hBdd
  have hs0 : s ≠ 0 := by omega
  obtain ⟨SS, hSS⟩ := hBdd w ⟨hw.1, by omega, [], rfl, Nat.zero_le _, by simp⟩
  have hSS' : ∀ t : ℂ, t ≠ 0 → TBB.Ew p nn F (b + s - 2) w (h ++ [(s - 1, t)]) ≤ SS :=
    fun t ht => hSS ⟨⟨t, ht⟩, rfl⟩
  obtain ⟨H, i1, i2, i3, Vec, hVec⟩ := GermFibreKernels.kolmogorov (TBB.NP p nn F (b + s - 1) w)
    (np_psd hA p hnn hF _ hbs w hw.1)
  have hrate : RateAt p nn F b s w h := by
    rcases Nat.lt_or_ge (b + s - 1) (P.r + 1) with hlt | hge
    · exact rate_low p hnn hF b s hb hs (by omega) w h hh
    · exact rate_top p hnn hF hCb b s hb hs (by omega) w hw.1 h hh
  have hcont : ∀ m, 1 ≤ m → ∀ a : C.LPt, D.ptSize a + m = b + s - 1 →
      ContinuousOn (fun c : ℂ => Vec (a ++ [(m, c)])) {0}ᶜ := fun m hm a ha =>
    GermFibreKernels.vec_continuousOn _ Vec hVec (fun c => a ++ [(m, c)]) {0}ᶜ
      (np_cont p hnn hF hCb _ hbs w hw.1 a a m hm ha ha)
  have hlocX : ∀ x : ℂ, x ≠ 0 → D.IsLocPt (GermRealisation.ptX s h x) (b + s - 2) := fun x hx =>
    LastBlockContinuity.isLocPt_app hh.1 (by omega) (inv_ne_zero hx) (by rw [hh.2]; omega)
  have hV : ∀ a c, GermFibreKernels.vOf 1 Vec a c = Vec (a ++ [(1, c)]) := by
    intro a c; simp [GermFibreKernels.vOf]
  have key : ∀ x x' : ℂ, x ≠ 0 → x' ≠ 0 →
      Integrable (fun c => ⟪GermFibreKernels.vOf 1 Vec (GermRealisation.ptX s h x) c, GermFibreKernels.vOf 1 Vec (GermRealisation.ptX s h x') c⟫_ℂ) ∧
      ∫ c, ⟪GermFibreKernels.vOf 1 Vec (GermRealisation.ptX s h x) c, GermFibreKernels.vOf 1 Vec (GermRealisation.ptX s h x') c⟫_ℂ =
        TBB.NP p nn F (b + s - 2) w (GermRealisation.ptX s h x) (GermRealisation.ptX s h x') := by
    intro x x' hx hx'
    have := np_integral hA p nn hF hCb (b + s - 2) (by omega) w hw.1 _ _ (hlocX x hx) (hlocX x' hx')
    rw [show b + s - 2 + 1 = b + s - 1 by omega] at this
    simpa only [hV, hVec] using this
  have memV : ∀ x : ℂ, x ≠ 0 → MemLp (GermFibreKernels.vOf 1 Vec (GermRealisation.ptX s h x)) 2 volume := by
    intro x hx
    have h1 : ContinuousOn (GermFibreKernels.vOf 1 Vec (GermRealisation.ptX s h x)) {0}ᶜ :=
      continuousOn_const.smul (hcont 1 le_rfl (GermRealisation.ptX s h x) (by rw [(hlocX x hx).2]; omega))
    have h2 := h1.aestronglyMeasurable (μ := volume) GermFibreKernels.measurableSet_ne_zero
    rw [Measure.restrict_eq_self_of_ae_mem (by filter_upwards [GermRealisation.ae_ne_zero] with z hz using hz)] at h2
    refine (memLp_two_iff_integrable_sq_norm h2).2 ?_
    refine (key x x hx hx).1.re.congr (Eventually.of_forall fun c => ?_)
    simp only
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hdiag : ∀ x : ℂ, x ≠ 0 → TBB.NP p nn F (b + s - 2) w (GermRealisation.ptX s h x) (GermRealisation.ptX s h x) =
      ((∫ D, ‖GermRealisation.utOf s (GermFibreKernels.vOf 1 Vec) h x D‖ ^ 2 : ℝ) : ℂ) := by
    intro x hx
    rw [← (key x x hx hx).2, GermRealisation.integral_inner_self_eq, ← PBK.integral_norm_cvec_sq s _ x hx,
      GermRealisation.cvec_utOf s _ h x hx]
  have hsup : ∀ x : ℂ, x ≠ 0 → ∫ D, ‖GermRealisation.utOf s (GermFibreKernels.vOf 1 Vec) h x D‖ ^ 2 ≤ SS := by
    intro x hx
    have h1 := hSS' x⁻¹ (inv_ne_zero hx)
    unfold TBB.Ew at h1
    have h2 := hdiag x hx
    unfold GermRealisation.ptX at h2
    rwa [h2, Complex.ofReal_re] at h1
  set d : ℝ := (Real.pi ^ (2 * (s - 1)))⁻¹ with hd
  have hszs : D.ptSize h + s = b + s - 1 := by rw [hh.2]; omega
  have hGD : PBK.GermD s cStd ((-1) ^ (s + 1)) ({h} : Finset C.LPt) (GermRealisation.utOf s (GermFibreKernels.vOf 1 Vec))
      (GermFibreKernels.btOf s d Vec) SS := by
    refine ⟨hs0, by simp [cStd], by simp, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h' hh' <;>
      rw [Finset.mem_singleton] at hh' <;> subst hh'
    · intro x hx
      exact (PBK.memLp_cvec s _ x hx).2 (by rw [GermRealisation.cvec_utOf s _ h' x hx]; exact memV x hx)
    · exact hsup
    · exact btOf_stronglyMeasurable s hs0 d Vec h' (hcont s (by omega) h' hszs)
    · intro K' hKc hK0
      have hsub : K' ⊆ {0}ᶜ := fun z hz hz0 => hK0 (by rw [Set.mem_singleton_iff.1 hz0] at hz; exact hz)
      have hc : ContinuousOn (fun z => ‖(((√d)⁻¹ : ℝ) : ℂ) • Vec (h' ++ [(s, z)])‖ ^ 2) K' :=
        ((continuousOn_const.smul (hcont s (by omega) h' hszs)).norm.pow 2).mono hsub
      refine (hc.congr fun z hz => ?_).integrableOn_compact hKc
      rw [GermFibreKernels.bz_btOf s hs0 d Vec h' z (fun h0 => hK0 (h0 ▸ hz))]
    · intro K' hKc hK0
      obtain ⟨Cst, hC⟩ := hrate H Vec hVec K' hKc hK0
      exact ⟨Cst, fun x hx => Eventually.of_forall fun D hD => hC x hx D hD⟩
  set Gk : C.LPt × ℂ → C.LPt × ℂ → ℂ := fun q q' =>
    TBB.NP p nn F (b + s - 2) w (GermRealisation.ptX s q.1 q.2) (GermRealisation.ptX s q'.1 q'.2) with hGk
  obtain ⟨hint, Pua, Paa, hblk, ⟨B', hB'⟩, hlim⟩ := hGD.germLoc_tail Gk (by
      intro h1 hh1 h2 hh2 x x' hx hx'
      rw [Finset.mem_singleton] at hh1 hh2
      rw [hh1, hh2]
      simp only [hGk, PBK.gramL, PBK.Uc]
      rw [GermRealisation.cvec_utOf s _ h x hx, GermRealisation.cvec_utOf s _ h x' hx', (key x x' hx hx').2])
    (PBK.Nhat s cStd (GermFibreKernels.btOf s d Vec)) (fun _ _ _ _ _ => rfl)
  have hdata : PBC.GermData (f := 1) {h} (fun _ => Gk) (fun _ => Pua) (fun _ => Paa)
      (fun _ => PBK.Nhat s cStd (GermFibreKernels.btOf s d Vec)) := by
    refine ⟨fun _ Xs hXs => hblk Xs hXs, ⟨max SS B' ⊔ 0, le_max_right _ _, fun _ q hq x hx => ?_⟩,
      fun _ q hq q' hq' σ => (hlim q hq q' hq' σ).1, fun _ q hq q' hq' σ => (hlim q hq q' hq' σ).2.1,
      fun _ q hq q' hq' σ => (hlim q hq q' hq' σ).2.2⟩
    refine ⟨?_, (hB' q hq x hx).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    rw [Finset.mem_singleton] at hq
    rw [hq]
    simp only [hGk]
    rw [hdiag x hx, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
    exact (hsup x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hE : ∀ z : ℂ, ((TBB.Ew p nn F (b + s - 1) w (h ++ [(s, z)]) : ℝ) : ℂ) =
      ⟪Vec (h ++ [(s, z)]), Vec (h ++ [(s, z)])⟫_ℂ := by
    intro z
    unfold TBB.Ew
    rw [hVec, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdens : ∀ z : ℂ, z ≠ 0 → ⟪PBK.bz s (GermFibreKernels.btOf s d Vec h) z, PBK.bz s (GermFibreKernels.btOf s d Vec h) z⟫_ℂ =
      ((Real.pi ^ (2 * (s - 1)) : ℝ) : ℂ) * (TBB.Ew p nn F (b + s - 1) w (h ++ [(s, z)]) : ℂ) := by
    intro z hz
    rw [GermFibreKernels.bz_btOf s hs0 d Vec h z hz, GermFibreKernels.inner_real_smul_smul, hE, hd, inv_sqrt_pi_pow, ← pow_add, two_mul]
  have hp0 : ((Real.pi ^ (2 * (s - 1)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  refine ⟨?_, ?_, fun ω₁ ω₂ hω => ?_⟩
  · have h1 := np_cont p hnn hF hCb _ hbs w hw.1 h h s (by omega) hszs hszs
    exact Complex.continuous_re.comp_continuousOn (ContinuousOn.comp
      (g := fun cc : ℂ × ℂ => TBB.NP p nn F (b + s - 1) w (h ++ [(s, cc.1)]) (h ++ [(s, cc.2)]))
      (f := fun z : ℂ => (z, z)) h1 (continuousOn_id.prodMk continuousOn_id) (fun z hz => ⟨hz, hz⟩))
  · have h1 := ((hint h (Finset.mem_singleton_self h) h (Finset.mem_singleton_self h)).const_mul
      ((Real.pi ^ (2 * (s - 1)) : ℝ) : ℂ)⁻¹).re
    refine h1.congr ?_
    filter_upwards [GermRealisation.ae_ne_zero] with z hz
    rw [hdens z hz, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
    simp
  · obtain ⟨A, hApd, hAb⟩ := exists_pd_of_germData h Gk Pua Paa _ hdata ω₁ ω₂ hω
    set l : ℝ := Real.pi⁻¹ * (Real.pi ^ (2 * (s - 1)))⁻¹ with hl
    have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hl0 : 0 ≤ l := by positivity
    have hl1 : l ≤ 1 := mul_le_one₀ (inv_le_one_of_one_le₀ hpi1) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hpi1))
    refine ⟨fun σ => (l : ℂ) * A σ, pdDual_smul hApd l hl0, fun σ _ => ?_⟩
    have hNh : PBK.Nhat s cStd (GermFibreKernels.btOf s d Vec) σ h h = ((Real.pi ^ (2 * (s - 1)) : ℝ) : ℂ) *
        ∫ z : ℂ, P5.fsv σ z * (TBB.Ew p nn F (b + s - 1) w (h ++ [(s, z)]) : ℂ) := by
      unfold PBK.Nhat
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [GermRealisation.ae_ne_zero] with z hz
      rw [hdens z hz, psi_cStd, smul_eq_mul]
      ring
    have h1 := hAb σ
    simp only [hGk, GermRealisation.ptX, inv_inv] at h1
    refine le_trans ?_ h1
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]
    have e : (Real.pi⁻¹ : ℂ) * (∫ z : ℂ, P5.fsv σ z * (TBB.Ew p nn F (b + s - 1) w (h ++ [(s, z)]) : ℂ)) +
        (l : ℂ) * A σ = (l : ℂ) * (PBK.Nhat s cStd (GermFibreKernels.btOf s d Vec) σ h h + A σ) := by
      have e1 : (l : ℂ) * ((Real.pi ^ (2 * (s - 1)) : ℝ) : ℂ) = (Real.pi⁻¹ : ℂ) := by
        rw [← Complex.ofReal_mul, hl, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, Complex.ofReal_inv]
      rw [hNh, mul_add, ← mul_assoc, e1]
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0]
    exact mul_le_of_le_one_left (norm_nonneg _) hl1
end GlobalTheory.LatticeGerm

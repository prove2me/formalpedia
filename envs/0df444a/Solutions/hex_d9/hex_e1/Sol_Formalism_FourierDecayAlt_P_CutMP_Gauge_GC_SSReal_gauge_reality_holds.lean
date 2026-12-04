-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSReal.gauge_reality_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:55:49.511139+00:00
-- url     : https://prove2.me/submissions/29da163a-6179-4d2c-94e6-61cc905d0465

import Definitions.hex_8b.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdjH
import Definitions.hex_7e.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSConst
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_cf.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnReal
import Theorems.hex_46.hex_4b.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSReal_ibp_dZb
import Theorems.hex_e7.hex_4e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSReal_dZb_conj
import Theorems.hex_61.hex_e3.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSReal_dZb_mul_gg
import Theorems.hex_6d.hex_71.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSReal_blk
import Theorems.hex_23.hex_a8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSReal_integ_of
import Theorems.hex_84.hex_53.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSReal_dZ_cont
import Theorems.hex_10.hex_04.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSReal_dZb_cont
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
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
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_a8.hex_25.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_GT_gg_ne
import Theorems.hex_35.hex_d0.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RadAdj_radial_adjoint_identity_holds
import Theorems.hex_38.hex_ec.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdjH_exists_proj
import Theorems.hex_84.hex_31.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdjH_hs_pair
import Theorems.hex_90.hex_73.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdjH_pt_of_tests
import Theorems.hex_ca.hex_95.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdjH_sec_expand
import Theorems.hex_ea.hex_2e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_ann_open
import Theorems.hex_65.hex_50.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_radial_adjoint_identity_holds
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_ad.hex_ba.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_of_le
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_c5.hex_35.Thm_Formalism_FourierDecayAlt_P_MAx1_An_gg_ne
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_b8.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_neg
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_26.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_neg
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_67.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Bdd_neg
import Theorems.hex_92.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_neg
import Theorems.hex_fd.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_of_le
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_24.hex_dd.Thm_Formalism_FourierDecayAlt_P_Mx2_gg_ne
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_8b.hex_ee.Thm_Formalism_FourierDecayAlt_P_Mx4_gg_ne
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_9d.hex_96.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_add
import Theorems.hex_a2.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_neg
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_8f.hex_e0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_neg
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_62.hex_78.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_neg
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_sub
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_6d.hex_66.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_neg
import Theorems.hex_ea.hex_4b.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_sub
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_ad.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_neg
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_96.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_neg
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_99.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_neg
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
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
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner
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
import Theorems.hex_31.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_sub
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSReal
open Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
set_option maxHeartbeats 4000000
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSReal
theorem _root_.solution : GTCReal := by
  intro Wp Wq _ _ _ _ _ _ P Bs X d hH e he hk A Bf hAB hC ρ ζ0 hζ0
  classical
  have hpl := hH.1
  have hk2 := hH.2.1
  have hTT : 0 < P.TT := mul_pos hpl.1.T_pos hpl.1.T'_pos
  let c0 : Fin P.r → ℂ := fun _ => 1
  have hc0 : c0 ∈ OmX P.r := fun _ => one_ne_zero
  let gg : ℂ → ℂ := fun ζ => (Complex.normSq ζ : ℂ) - (P.TT : ℂ)
  have gg_cont : Continuous gg :=
    (Complex.continuous_ofReal.comp Complex.continuous_normSq).sub continuous_const
  have gg_ne : ∀ ζ ∈ Ann P, gg ζ ≠ 0 := by
    intro ζ hζ h0
    have h2 : P.TT < Complex.normSq ζ := hζ
    have h3 : ((Complex.normSq ζ - P.TT : ℝ) : ℂ) = 0 := by push_cast; exact h0
    have h4 : Complex.normSq ζ - P.TT = 0 := by exact_mod_cast h3
    linarith
  have gg_sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) gg := by
    have : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ζ : ℂ => Complex.normSq ζ) := by
      simp only [Complex.normSq_apply]
      exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
        (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
    exact (Complex.ofRealCLM.contDiff.comp this).sub contDiff_const

  let Yr : ℝ := 1 + ∑ i ∈ Finset.Icc 1 (P.k - 1), |M.rho P ρ i|
  have hxR : M.xC P ρ (Yr : ℂ) = ((∏ i ∈ Finset.Icc 1 (P.k - 1), (Yr + M.rho P ρ i) : ℝ) : ℂ) := by
    unfold M.xC; push_cast; rfl
  have hxne : M.xC P ρ (Yr : ℂ) ≠ 0 := by
    rw [hxR]
    have : (∏ i ∈ Finset.Icc 1 (P.k - 1), (Yr + M.rho P ρ i)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      have h1 : |M.rho P ρ i| ≤ ∑ j ∈ Finset.Icc 1 (P.k - 1), |M.rho P ρ j| :=
        Finset.single_le_sum (f := fun j => |M.rho P ρ j|) (fun j _ => abs_nonneg _) hi
      have h2 := neg_abs_le (M.rho P ρ i)
      have h3 : 0 < Yr + M.rho P ρ i := by simp only [Yr]; linarith
      exact h3.ne'
    exact_mod_cast this
  have hxr : (starRingEnd ℂ) (M.xC P ρ (Yr : ℂ)) = M.xC P ρ (Yr : ℂ) := by
    rw [hxR, Complex.conj_ofReal]
  set x := M.xC P ρ (Yr : ℂ) with hxdef

  have key : ∀ F G : ℂ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F → HasCompactSupport F → tsupport F ⊆ Ann P →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → HasCompactSupport G → tsupport G ⊆ Ann P →
      ∫ ζ, star (F ζ) * (gg ζ * (Bf ρ ζ - star (A ρ ζ))) * G ζ = 0 := by
    intro F G hF hFc hFs hG hGc hGs
    obtain ⟨Φ, hΦr, hΦP⟩ := SSAdjH.exists_proj P Bs hpl hk2 e he d hk F hF.contDiffOn ρ
    obtain ⟨Ψ, hΨr, hΨP⟩ := SSAdjH.exists_proj P Bs hpl hk2 e he d hk G hG.contDiffOn ρ
    have hvan : ∀ (Z : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') (H : ℂ → ℂ),
        (∀ σ (q : MA.Qp P.r P.TT), rawR P Bs.μsec e (Z : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) σ q =
          (if σ = ρ then 1 else 0) * H q.1.2) →
        ∀ ζ ∈ Ann P, ζ ∉ tsupport H → (Z : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c0 (NF.muZ P.k P.r Bs.μsec ζ) = 0 := by
      intro Z H hZ ζ hζ hn
      have hs := SSAdjH.sec_expand P Bs hpl hk2 e he Z ⟨(c0, ζ), ⟨fun _ => one_ne_zero, hζ⟩⟩
      refine hs.trans (Finset.sum_eq_zero fun σ _ => ?_)
      rw [hZ, image_eq_zero_of_notMem_tsupport hn]
      simp
    have radj := radial_adjoint_identity_holds Wp Wq P Bs X d hH (Yr : ℂ) 1 0 c0 hc0 Φ Ψ
      ⟨tsupport F ∪ tsupport G, hFc.isCompact.union hGc.isCompact, Set.union_subset hFs hGs,
        fun ζ hζ hn => ⟨hvan Φ F hΦr ζ hζ (fun h => hn (Or.inl h)), hvan Ψ G hΨr ζ hζ (fun h => hn (Or.inr h))⟩⟩
    rw [show star (Yr : ℂ) = (Yr : ℂ) from Complex.conj_ofReal Yr] at radj

    have eL : Set.EqOn (fun ζ => (((wR P.k P.TT ζ) ^ 2 : ℝ) : ℂ) *
        inner ℂ (B.hsVec (((X.t (Yr : ℂ) 1 0 Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') : Q.Fn P.k P.r (Wq →L[ℂ] Wp))
          c0 (NF.muZ P.k P.r Bs.μsec ζ))) (B.hsVec ((Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c0 (NF.muZ P.k P.r Bs.μsec ζ))))
        (fun ζ => star (x * (-(gg ζ * (NF.dZ F ζ + A ρ ζ * F ζ)) - ((Yr : ℂ) + 1 / 2) * (star ζ * F ζ))) * G ζ)
        (Ann P) := by
      intro ζ hζ
      let q : MA.Qp P.r P.TT := ⟨(c0, ζ), ⟨fun _ => one_ne_zero, hζ⟩⟩
      have hp := SSAdjH.hs_pair P Bs hpl hk2 e he (X.t (Yr : ℂ) 1 0 Φ) Ψ q
      refine hp.trans ?_
      rw [Finset.sum_eq_single ρ]
      · rw [hΨr ρ q, if_pos rfl, one_mul, (blk P Bs X d hH e he hk A Bf hAB hC ρ (Yr : ℂ) F hF.contDiffOn Φ hΦr hΦP q).1]
      · intro σ _ hσ; rw [hΨr σ q, if_neg hσ, zero_mul, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have eR : Set.EqOn (fun ζ => (((wR P.k P.TT ζ) ^ 2 : ℝ) : ℂ) *
        inner ℂ (B.hsVec ((Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c0 (NF.muZ P.k P.r Bs.μsec ζ)))
          (B.hsVec (((X.t (Yr : ℂ) 0 1 Ψ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') : Q.Fn P.k P.r (Wq →L[ℂ] Wp))
            c0 (NF.muZ P.k P.r Bs.μsec ζ))))
        (fun ζ => star (F ζ) * (x * (-(gg ζ * (-NF.dZb G ζ + Bf ρ ζ * G ζ)) - ((Yr : ℂ) - 1 / 2) * (ζ * G ζ))))
        (Ann P) := by
      intro ζ hζ
      let q : MA.Qp P.r P.TT := ⟨(c0, ζ), ⟨fun _ => one_ne_zero, hζ⟩⟩
      have hp := SSAdjH.hs_pair P Bs hpl hk2 e he Φ (X.t (Yr : ℂ) 0 1 Ψ) q
      refine hp.trans ?_
      rw [Finset.sum_eq_single ρ]
      · rw [hΦr ρ q, if_pos rfl, one_mul, (blk P Bs X d hH e he hk A Bf hAB hC ρ (Yr : ℂ) G hG.contDiffOn Ψ hΨr hΨP q).2]
      · intro σ _ hσ; rw [hΦr σ q, if_neg hσ, zero_mul, star_zero, zero_mul]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [setIntegral_congr_fun (ann_open P).measurableSet eL, setIntegral_congr_fun (ann_open P).measurableSet eR]
      at radj
    have hGz : ∀ ζ, ζ ∉ Ann P → G ζ = 0 := fun ζ h => image_eq_zero_of_notMem_tsupport (fun h' => h (hGs h'))
    have hFz : ∀ ζ, ζ ∉ Ann P → F ζ = 0 := fun ζ h => image_eq_zero_of_notMem_tsupport (fun h' => h (hFs h'))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun ζ h => by rw [hGz ζ h, mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun ζ h => by rw [hFz ζ h, star_zero, zero_mul])]
      at radj
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast le_top)
    have hG1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast le_top)
    have cF := hF.continuous
    have cG := hG.continuous
    have cdF := dZ_cont hF1
    have cdG := dZb_cont hG1
    have cA : ContinuousOn (A ρ) (Ann P) := (hAB ρ).1.continuousOn
    have cB : ContinuousOn (Bf ρ) (Ann P) := (hAB ρ).2.continuousOn
    let Lf : ℂ → ℂ := fun ζ => star (x * (-(gg ζ * (NF.dZ F ζ + A ρ ζ * F ζ)) - ((Yr : ℂ) + 1 / 2) * (star ζ * F ζ))) * G ζ
    let Rf : ℂ → ℂ := fun ζ => star (F ζ) * (x * (-(gg ζ * (-NF.dZb G ζ + Bf ρ ζ * G ζ)) - ((Yr : ℂ) - 1 / 2) * (ζ * G ζ)))
    let Ja : ℂ → ℂ := fun ζ => G ζ * gg ζ * star (NF.dZ F ζ)
    let Jb : ℂ → ℂ := fun ζ => (NF.dZb G ζ * gg ζ + G ζ * ζ) * star (F ζ)
    let Kf : ℂ → ℂ := fun ζ => star (F ζ) * (gg ζ * (Bf ρ ζ - star (A ρ ζ))) * G ζ
    have iL : Integrable Lf := integ_of P Lf G (by
        simp only [Lf]
        exact (continuous_star.comp_continuousOn (continuousOn_const.mul
          ((((gg_cont.continuousOn.mul (cdF.continuousOn.add (cA.mul cF.continuousOn)))).neg).sub
            (continuousOn_const.mul (continuous_star.continuousOn.mul cF.continuousOn))))).mul cG.continuousOn)
      hGc hGs (fun ζ h => by simp only [Lf]; rw [h, mul_zero])
    have iR : Integrable Rf := integ_of P Rf F (by
        simp only [Rf]
        exact (continuous_star.comp_continuousOn cF.continuousOn).mul (continuousOn_const.mul
          ((gg_cont.continuousOn.mul ((cdG.continuousOn.neg).add (cB.mul cG.continuousOn))).neg.sub
            (continuousOn_const.mul (continuousOn_id.mul cG.continuousOn)))))
      hFc hFs (fun ζ h => by simp only [Rf]; rw [h, star_zero, zero_mul])
    have iJa : Integrable Ja := integ_of P Ja G (by
        simp only [Ja]
        exact ((cG.mul gg_cont).mul (continuous_star.comp cdF)).continuousOn)
      hGc hGs (fun ζ h => by simp only [Ja]; rw [h, zero_mul, zero_mul])
    have iJb : Integrable Jb := integ_of P Jb F (by
        simp only [Jb]
        exact (((cdG.mul gg_cont).add (cG.mul continuous_id)).mul (continuous_star.comp cF)).continuousOn)
      hFc hFs (fun ζ h => by simp only [Jb]; rw [h, star_zero, mul_zero])
    have iK : Integrable Kf := integ_of P Kf G (by
        simp only [Kf]
        exact ((continuous_star.comp_continuousOn cF.continuousOn).mul (gg_cont.continuousOn.mul
          (cB.sub (continuous_star.comp_continuousOn cA)))).mul cG.continuousOn)
      hGc hGs (fun ζ h => by simp only [Kf]; rw [h, mul_zero])
    have hpt : ∀ ζ, Lf ζ - Rf ζ = x * (-(Ja ζ + Jb ζ) + Kf ζ) := by
      intro ζ
      simp only [Lf, Rf, Ja, Jb, Kf, gg, Complex.star_def, map_mul, map_sub, map_neg, map_add, Complex.conj_ofReal,
        Complex.conj_conj, map_div₀, map_one, map_ofNat, hxr]
      ring
    have hibp := ibp_dZb (fun w => G w * gg w) (fun w => star (F w)) (hG1.mul (gg_sm.of_le (by exact_mod_cast le_top)))
      (Complex.conjCLE.contDiff.comp hF1) (hFc.comp_left (star_zero _))
    have eJa : (fun w => G w * gg w * NF.dZb (fun w => star (F w)) w) = Ja := by
      funext w; simp only [Ja]; rw [dZb_conj F w (hF1.differentiable one_ne_zero w)]
    have eJb : (fun w => NF.dZb (fun w => G w * gg w) w * star (F w)) = Jb := by
      funext w; simp only [Jb, gg]; rw [dZb_mul_gg G P.TT w (hG1.differentiable one_ne_zero w)]
    rw [eJa, eJb] at hibp
    have hsum : ∫ ζ, (Lf ζ - Rf ζ) = 0 := by rw [integral_sub iL iR, radj, sub_self]
    have h1 : (fun ζ => Lf ζ - Rf ζ) = fun ζ => ((-x) * Ja ζ + ((-x) * Jb ζ + x * Kf ζ)) := by
      funext ζ; rw [hpt]; ring
    rw [h1, integral_add (iJa.const_mul _)
        (show Integrable (fun ζ => (-x) * Jb ζ + x * Kf ζ) from (iJb.const_mul _).add (iK.const_mul _)),
      integral_add (iJb.const_mul _) (iK.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
      hibp] at hsum
    have h2 : x * (∫ ζ, Kf ζ) = 0 := by linear_combination hsum
    exact (mul_eq_zero.1 h2).resolve_left hxne

  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (ann_open P) ζ0 hζ0
  let χ : ContDiffBump ζ0 := ⟨ε / 3, 2 * ε / 3, by positivity, by linarith⟩
  let kk : ℂ → ℂ := fun ζ => gg ζ * (Bf ρ ζ - star (A ρ ζ))
  have ckk : ContinuousOn kk (Ann P) :=
    gg_cont.continuousOn.mul ((hAB ρ).2.continuousOn.sub (continuous_star.comp_continuousOn (hAB ρ).1.continuousOn))
  have hballA : Metric.ball ζ0 (ε / 3) ⊆ Ann P := (Metric.ball_subset_ball (by linarith)).trans hball
  have hχs : tsupport (fun ζ => ((χ ζ : ℝ) : ℂ)) ⊆ Ann P := by
    refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by simp only [χ]; linarith)).trans hball
  have hH0 := SSAdjH.pt_of_tests (U := Metric.ball ζ0 (ε / 3)) Metric.isOpen_ball
    (H := fun ζ => ((χ ζ : ℝ) : ℂ) * kk ζ)
    ((Complex.continuous_ofReal.comp χ.continuous).continuousOn.mul (ckk.mono hballA))
    (fun φ hφ hφc hφs => by
      have := key (fun ζ => ((χ ζ : ℝ) : ℂ)) (fun ζ => ((φ ζ : ℝ) : ℂ))
        (Complex.ofRealCLM.contDiff.comp χ.contDiff) (χ.hasCompactSupport.comp_left Complex.ofReal_zero) hχs
        (Complex.ofRealCLM.contDiff.comp hφ) (hφc.comp_left Complex.ofReal_zero)
        ((tsupport_comp_subset Complex.ofReal_zero _).trans (hφs.trans hballA))
      rw [← this]
      congr 1
      funext ζ
      simp only [kk, Complex.real_smul, Complex.star_def, Complex.conj_ofReal]
      ring)
    ζ0 (Metric.mem_ball_self (by positivity))
  have h1 : χ ζ0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  simp only [h1, Complex.ofReal_one, one_mul, kk] at hH0
  have := (mul_eq_zero.1 hH0).resolve_left (gg_ne ζ0 hζ0)
  exact sub_eq_zero.1 this
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSReal

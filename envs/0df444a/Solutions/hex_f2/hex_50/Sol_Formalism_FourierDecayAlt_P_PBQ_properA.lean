-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBQ.properA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:52:51.241741+00:00
-- url     : https://prove2.me/submissions/73092b12-47ed-4554-8127-23ded8653ffe

import Definitions.hex_a2.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixBlockThreeMul
import Definitions.hex_bf.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDomP
import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
import Definitions.hex_98.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GNConjTranspose
import Theorems.hex_52.hex_e6.Thm_Formalism_FourierDecayAlt_P_PBQ_muP_conj_unipotent
import Theorems.hex_e7.hex_35.Thm_Formalism_FourierDecayAlt_P_PBQ_embG_uni_conj
import Theorems.hex_c0.hex_9f.Thm_Formalism_FourierDecayAlt_P_PBQ_rn_uni
import Theorems.hex_23.hex_ae.Thm_Formalism_FourierDecayAlt_P_PBQ_gN_le_inv
import Theorems.hex_63.hex_d9.Thm_Formalism_FourierDecayAlt_P_PBQ_embG_uni_mid
import Theorems.hex_35.hex_95.Thm_Formalism_FourierDecayAlt_P_PBQ_cont_embG
import Theorems.hex_ba.hex_c6.Thm_Formalism_FourierDecayAlt_P_PBQ_closedGV
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_10.hex_d5.Thm_CCRuleCW_entry_le_gN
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
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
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
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap
import Theorems.hex_81.hex_52.Thm_Formalism_FourierDecayAlt_P_B6_gN_continuous
import Theorems.hex_b1.hex_9f.Thm_Formalism_FourierDecayAlt_P_B6_gN_mul_le
import Theorems.hex_d8.hex_ca.Thm_Formalism_FourierDecayAlt_P_B6_gN_nonneg
import Theorems.hex_70.hex_be.Thm_Formalism_FourierDecayAlt_P_B6_inv_eq_hermitian_form_conjTranspose
import Theorems.hex_84.hex_59.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_inv
import Theorems.hex_1f.hex_d5.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_mul
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_4d.hex_d2.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_embG_mul
import Theorems.hex_0a.hex_cb.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_leviElement_mul
import Theorems.hex_8f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Dx3_entry_le_gN
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_5c.hex_5d.Thm_Formalism_FourierDecayAlt_P_FiniteSumLocalExpansion_gv_inv
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_91.hex_49.Thm_Formalism_FourierDecayAlt_P_HeisenbergLevelMinors_norm_le_gN
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_57.hex_99.Thm_Formalism_FourierDecayAlt_P_JCTx5_castM_rfl
import Theorems.hex_eb.hex_4a.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_embG_inv
import Theorems.hex_a6.hex_f1.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_embG_mul
import Theorems.hex_98.hex_b2.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_embG_nset
import Theorems.hex_6e.hex_59.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_embedded_group_measure_preserving
import Theorems.hex_b6.hex_c3.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_rn_nset
import Theorems.hex_7d.hex_93.Thm_Formalism_FourierDecayAlt_P_ListSumSplittings_entry_le_gN
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_08.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_F_z_mem
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_9d.hex_96.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_add
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_c5.hex_78.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B3
import Theorems.hex_67.hex_9e.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B6
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_6a.hex_8b.Thm_Formalism_FourierDecayAlt_P_PBM_embG_inv
import Theorems.hex_bb.hex_b3.Thm_Formalism_FourierDecayAlt_P_PBM_muP_one
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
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
import Theorems.hex_f1.hex_b6.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_gN_mul_le
import Theorems.hex_95.hex_e9.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_norm_le_gN
import Theorems.hex_15.hex_d0.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_norm_le_gN
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_1a.hex_12.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_orbit
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_f6.hex_63.Thm_Formalism_FourierDecayAlt_P_Ux3_rn_nset
import Theorems.hex_eb.hex_73.Thm_Formalism_FourierDecayAlt_P_Ux3_uni_inv
import Theorems.hex_b5.hex_5e.Thm_Formalism_FourierDecayAlt_P_Ux3_uni_nset
import Theorems.hex_1f.hex_ab.Thm_Formalism_FourierDecayAlt_P_Ux5_entry_le_gN
import Theorems.hex_92.hex_d8.Thm_Formalism_FourierDecayAlt_P_Ux6_entry_le_gN
import Theorems.hex_24.hex_c1.Thm_Formalism_FourierDecayAlt_P_Ux6_norm_le_gN_Rn
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_d2.hex_52.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_gN_nonneg
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_da.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_orbit
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_95.hex_1b.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_compact
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_27.hex_be.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_inv
import Theorems.hex_a9.hex_31.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_mul
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_08.hex_6c.Thm_PI_PolynomialProperness_GN_entry_le_gN
import Theorems.hex_6f.hex_c5.Thm_PI_PolynomialProperness_GN_gN_mul_le
import Theorems.hex_e0.hex_4e.Thm_PI_PolynomialProperness_GN_gN_nonneg
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_05.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_DetB_entry_le_gN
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
import Theorems.hex_2b.hex_09.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_XI_gN_nonneg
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
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBQ
theorem _root_.solution (Bj : B.RealPlaceData k ρ Wp Wq) (B0 : B.RealPlaceData k (p + ρ) Wp Wq)
    (hmuP : ∀ q : Matrix (Fin p) (Fin p) ℂ, IsUnit q.det → U.muP k p ρ q ∈ B.GV k (p + ρ))
    (hM : ∀ y ∈ domP k (p + ρ) p B0.z B0.z', y ∈ B.GV k (p + ρ) →
      ∃ q : Matrix (Fin p) (Fin p) ℂ, IsUnit q.det ∧ ∃ V ∈ nhds y, IsCompact V ∧
        ∀ g ∈ V, g ∈ B.GV k (p + ρ) → U.muP k p ρ q * g ∈ JF.Om k (p + ρ) B0.z B0.z')
    (Cs : Set (B.Mat k (p + ρ))) (hCs : IsCompact Cs) :
    PartialBesselProperness.Proper Bj B0 rfl Cs (domP k (p + ρ) p B0.z B0.z') := by
  intro y hy
  by_cases hyG : y ∈ B.GV k (p + ρ)
  swap
  · exact ⟨(B.GV k (p + ρ))ᶜ, (closedGV k (p + ρ)).isOpen_compl.mem_nhds hyG, ∅, isCompact_empty,
      fun g hg hgG => absurd hgG hg⟩
  obtain ⟨q, hq, V, hV, hVc, hVO⟩ := hM y hy hyG
  have hqi : IsUnit q⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hq.ringInverse

  set KO := (fun g => U.muP k p ρ q * g) '' (V ∩ B.GV k (p + ρ)) with hKOdef
  have hKOc : IsCompact KO :=
    (hVc.inter_right (closedGV k (p + ρ))).image (continuous_const.mul continuous_id)
  have hKO : KO ⊆ JF.Om k (p + ρ) B0.z B0.z' := by
    rintro _ ⟨g, ⟨hgV, hgG⟩, rfl⟩; exact hVO g hgV hgG
  obtain ⟨C, hC0, hC⟩ := Formalism.FourierDecayAlt.P.WeakDominationMajorants.Orb.orbit B0.z B0.z' KO hKOc hKO

  have hW : IsCompact (UWset k ρ Bj.z) := Formalism.FourierDecayAlt.P.weyl_subgroup_compact k ρ Bj.z Bj.z_mem Bj.T_pos
  have hW' : IsCompact (UWset k (p + ρ) B0.z') :=
    Formalism.FourierDecayAlt.P.weyl_subgroup_compact k (p + ρ) B0.z' B0.z'_mem B0.T'_pos
  set Kc := (fun t : B.Mat k ρ × B.Mat k (p + ρ) × B.Mat k (p + ρ) =>
    U.embG k p ρ t.1 * U.muP k p ρ q * t.2.1 * (Hpk k (p + ρ) * t.2.2ᴴ * Hpk k (p + ρ))) ''
      (UWset k ρ Bj.z ×ˢ Cs ×ˢ UWset k (p + ρ) B0.z') with hKcdef
  have hKcc : IsCompact Kc := by
    refine (hW.prod (hCs.prod hW')).image ?_
    have h1 : Continuous (fun t : B.Mat k ρ × B.Mat k (p + ρ) × B.Mat k (p + ρ) => U.embG k p ρ t.1) :=
      (cont_embG (k := k) (p := p) (ρ := ρ)).comp continuous_fst
    exact ((h1.mul continuous_const).mul continuous_snd.fst).mul
      ((continuous_const.mul continuous_snd.snd.matrix_conjTranspose).mul continuous_const)
  obtain ⟨M, hMb⟩ := hKcc.exists_bound_of_continuousOn Formalism.FourierDecayAlt.P.B6.gN_continuous.continuousOn
  set M0 : ℝ := max M 0 with hM0
  have hM00 : 0 ≤ M0 := le_max_right _ _
  set B1 : ℝ := C * M0 ^ (2 * (p + ρ) + 1) with hB1
  have hB10 : 0 ≤ B1 := mul_nonneg hC0 (pow_nonneg hM00 _)

  have hνc : IsCompact (Metric.closedBall (0 : Mt k ρ) B1) := isCompact_closedBall _ _
  have hfν : Continuous (fun ν : Mt k ρ => B.gN (U.embG k p ρ (Hpk k ρ * (Matrix.of ν : B.Mat k ρ)ᴴ * Hpk k ρ))) := by
    have hof : Continuous (fun ν : Mt k ρ => (Matrix.of ν : B.Mat k ρ)) := continuous_id
    exact Formalism.FourierDecayAlt.P.B6.gN_continuous.comp (cont_embG.comp
      ((continuous_const.mul hof.matrix_conjTranspose).mul continuous_const))
  obtain ⟨cν, hcν⟩ := hνc.exists_bound_of_continuousOn hfν.continuousOn

  have hfW : Continuous (fun t : B.Mat k ρ => B.gN (U.embG k p ρ t) + B.gN (U.embG k p ρ (Hpk k ρ * tᴴ * Hpk k ρ)) +
      B.gN t) := by
    refine ((Formalism.FourierDecayAlt.P.B6.gN_continuous.comp cont_embG).add (Formalism.FourierDecayAlt.P.B6.gN_continuous.comp (cont_embG.comp
      ((continuous_const.mul continuous_id.matrix_conjTranspose).mul continuous_const)))).add
      Formalism.FourierDecayAlt.P.B6.gN_continuous
  obtain ⟨cW, hcW⟩ := hW.exists_bound_of_continuousOn hfW.continuousOn
  set gH : ℝ := B.gN (Hpk k (p + ρ)) with hgH
  set B2 : ℝ := gH ^ 2 * (max cν 0 * B1) with hB2
  set B3 : ℝ := B.gN (U.muP k p ρ q⁻¹) * (max cW 0 * B2 * max cW 0) * B.gN (U.muP k p ρ q) with hB3
  set Rb : ℝ := max (max (max cW 0) B1) B3 with hRb
  refine ⟨V, hV, Metric.closedBall 0 Rb, isCompact_closedBall _ _, ?_⟩
  intro g hgV hgG x hx hxK ξ hξ hcC
  apply hxK
  rw [Formalism.FourierDecayAlt.P.Dx2.MN.castM_rfl] at hcC

  set h : B.Mat k ρ := Matrix.of x.1.1 with hhdef
  set ν : B.Mat k ρ := Matrix.of x.1.2 with hνdef
  set n' : B.Mat k (p + ρ) := Matrix.of ξ.2 with hn'def
  set h' : B.Mat k (p + ρ) := Matrix.of ξ.1 with hh'def
  have hhW : h ∈ UWset k ρ Bj.z := hx.1
  have hνN : ν ∈ Nset k ρ := hx.2
  have hhG : h ∈ B.GV k ρ := hx.1.1
  have hνG : ν ∈ B.GV k ρ := hx.2.1
  have hhu : IsUnit h.det := Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hhG
  have hνu : IsUnit ν.det := Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hνG
  have hsP : sP Bj x = U.Rn k p ρ (-x.2) * U.embG k p ρ (h⁻¹ * ν⁻¹) := by unfold sP; rw [if_pos hx]
  have hembG : ∀ y : B.Mat k ρ, y ∈ B.GV k ρ → U.embG k p ρ y ∈ B.GV k (p + ρ) := fun y hy => by
    rw [← Formalism.FourierDecayAlt.P.Dx2.Tower.lev_eq_embG]; exact Formalism.FourierDecayAlt.P.Dx2.Tower.lev_GV p ρ y hy

  obtain ⟨a0, b0, c0, hRn⟩ := rn_uni (k := k) (p := p) (ρ := ρ) (-x.2)
  set R' := U.muP k p ρ q * U.Rn k p ρ (-x.2) * U.muP k p ρ q⁻¹ with hR'def
  have hR'G : R' ∈ B.GV k (p + ρ) :=
    Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul (hmuP q hq) (LeftFubiniLemmas.rn_nset _).1) (hmuP q⁻¹ hqi)
  set U1 := U.embG k p ρ h * R' * U.embG k p ρ h⁻¹ with hU1def
  have hU1G : U1 ∈ B.GV k (p + ρ) :=
    Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul (hembG h hhG) hR'G) (hembG _ (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_inv hhG))
  have hU1form : U1 = U.blk3 1 (q * a0 * h⁻¹) (q * b0 * (G.wMat p * (q⁻¹)ᴴ⁻¹ * G.wMat p)) 0 1
      (h * (c0 * (G.wMat p * (q⁻¹)ᴴ⁻¹ * G.wMat p))) 0 0 1 := by
    rw [hU1def, hR'def, hRn, muP_conj_unipotent q hq, embG_uni_conj h hhu]
  have hU1N : U1 ∈ Nset k (p + ρ) := by
    have hG' := hU1G
    rw [hU1form] at hG' ⊢
    exact Formalism.FourierDecayAlt.P.Ux3.uni_nset _ _ _ hG'
  set n1inv := U1 * U.embG k p ρ ν⁻¹ with hn1invdef
  have hn1invN : n1inv ∈ Nset k (p + ρ) :=
    Formalism.QuantumDeterminants.WeylGroupFacts.mem_n_mul hU1N (LeftFubiniLemmas.embG_nset (Formalism.QuantumDeterminants.WeylGroupFacts.mem_n_inv hνN))
  set n1 := n1inv⁻¹ with hn1def
  have hn1N : n1 ∈ Nset k (p + ρ) := Formalism.QuantumDeterminants.WeylGroupFacts.mem_n_inv hn1invN
  have hn1inv : n1⁻¹ = n1inv := Matrix.nonsing_inv_nonsing_inv _ (Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hn1invN.1)

  have hq1 : U.muP k p ρ q⁻¹ * U.muP k p ρ q = 1 := by
    rw [Formalism.FourierDecayAlt.P.Dx2.Split.leviElement_mul, Matrix.nonsing_inv_mul _ hq, Formalism.FourierDecayAlt.P.PBM.muP_one]
  have hcomm : ∀ (y : B.Mat k ρ) (X : B.Mat k (p + ρ)),
      U.embG k p ρ y * (U.muP k p ρ q * X) = U.muP k p ρ q * (U.embG k p ρ y * X) := fun y X => by
    rw [← Matrix.mul_assoc, LeftFubiniLemmas.embedded_group_measure_preserving k p ρ y q, Matrix.mul_assoc]
  have hh'u : h' * h'⁻¹ = 1 := Matrix.mul_nonsing_inv _ (Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hξ.1.1)
  have hmid : ∀ X : B.Mat k (p + ρ), U.muP k p ρ q⁻¹ * (U.embG k p ρ h⁻¹ * (U.embG k p ρ ν⁻¹ *
      (U.muP k p ρ q * X))) = U.embG k p ρ h⁻¹ * (U.embG k p ρ ν⁻¹ * X) := fun X => by
    rw [hcomm ν⁻¹ X, hcomm h⁻¹, ← Matrix.mul_assoc, hq1, Matrix.one_mul]
  have key : n1inv * (U.muP k p ρ q * g) * n' =
      U.embG k p ρ h * U.muP k p ρ q * (sP Bj x * g * n' * h') * h'⁻¹ := by
    rw [hsP, LeftFubiniLemmas.embG_mul, hn1invdef, hU1def, hR'def]
    simp only [Matrix.mul_assoc]
    rw [hmid, hh'u, Matrix.mul_one]
  have hKc : n1inv * (U.muP k p ρ q * g) * n' ∈ Kc := by
    rw [key]
    refine ⟨(h, sP Bj x * g * n' * h', h'), ⟨hhW, hcC, hξ.1⟩, ?_⟩
    simp only []
    rw [Formalism.FourierDecayAlt.P.B6.inv_eq_hermitian_form_conjTranspose hξ.1.1]
  have hg'KO : U.muP k p ρ q * g ∈ KO := ⟨g, ⟨hgV, hgG⟩, rfl⟩
  have hbd1 := (hC _ hg'KO n1 hn1N n' hξ.2).1
  rw [hn1inv] at hbd1
  have hgNle : B.gN (n1inv * (U.muP k p ρ q * g) * n') ≤ M0 := by
    have := hMb _ hKc
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  have hn1b : B.gN n1 ≤ B1 := hbd1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Formalism.FourierDecayAlt.P.B6.gN_nonneg _) hgNle _) hC0)

  have hn1form : n1 = U.embG k p ρ ν * U1⁻¹ := by
    rw [hn1def, hn1invdef, Matrix.mul_inv_rev, LeftFubiniLemmas.embG_inv hνu,
      Matrix.nonsing_inv_nonsing_inv _ (Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh (hembG ν hνG))]
  have hνb : ‖x.1.2‖ ≤ B1 := by
    refine (pi_norm_le_iff_of_nonneg hB10).2 fun i => (pi_norm_le_iff_of_nonneg hB10).2 fun j => ?_
    have e := embG_uni_mid (p := p) ν (-(q * a0 * h⁻¹))
      ((q * a0 * h⁻¹) * (h * (c0 * (G.wMat p * (q⁻¹)ᴴ⁻¹ * G.wMat p))) -
        q * b0 * (G.wMat p * (q⁻¹)ᴴ⁻¹ * G.wMat p)) (-(h * (c0 * (G.wMat p * (q⁻¹)ᴴ⁻¹ * G.wMat p)))) i j
    rw [← Formalism.FourierDecayAlt.P.Ux3.uni_inv, ← hU1form, ← hn1form] at e
    show ‖ν i j‖ ≤ B1
    rw [← e]
    exact (Formalism.FourierDecayAlt.P.Ux6.entry_le_gN _ _ _).trans hn1b

  have hU1inv : U1⁻¹ = U.embG k p ρ ν⁻¹ * n1 := by
    rw [hn1form, ← Matrix.mul_assoc, LeftFubiniLemmas.embG_inv hνu, Matrix.nonsing_inv_mul _
      (Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh (hembG ν hνG)), Matrix.one_mul]
  have hνinv : ν⁻¹ = Hpk k ρ * (Matrix.of x.1.2 : B.Mat k ρ)ᴴ * Hpk k ρ := Formalism.FourierDecayAlt.P.B6.inv_eq_hermitian_form_conjTranspose hνG
  have hcνb : B.gN (U.embG k p ρ ν⁻¹) ≤ max cν 0 := by
    rw [hνinv]
    have := hcν x.1.2 (by rw [Metric.mem_closedBall, dist_zero_right]; exact hνb)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  have hU1ib : B.gN U1⁻¹ ≤ max cν 0 * B1 := by
    rw [hU1inv]
    exact (Formalism.FourierDecayAlt.P.B6.gN_mul_le _ _).trans (mul_le_mul hcνb hn1b (Formalism.FourierDecayAlt.P.B6.gN_nonneg _) (le_max_right _ _))
  have hU1b : B.gN U1 ≤ B2 :=
    (gN_le_inv hU1G).trans (mul_le_mul_of_nonneg_left hU1ib (pow_nonneg (Formalism.FourierDecayAlt.P.B6.gN_nonneg _) _))

  have hWb : ∀ t ∈ UWset k ρ Bj.z, B.gN (U.embG k p ρ t) ≤ max cW 0 ∧
      B.gN (U.embG k p ρ (Hpk k ρ * tᴴ * Hpk k ρ)) ≤ max cW 0 ∧ B.gN t ≤ max cW 0 := by
    intro t ht
    have := hcW t ht
    rw [Real.norm_eq_abs] at this
    have h0 := Formalism.FourierDecayAlt.P.B6.gN_nonneg (U.embG k p ρ t)
    have h1 := Formalism.FourierDecayAlt.P.B6.gN_nonneg (U.embG k p ρ (Hpk k ρ * tᴴ * Hpk k ρ))
    have h2 := Formalism.FourierDecayAlt.P.B6.gN_nonneg t
    have hle := (le_abs_self _).trans this
    refine ⟨?_, ?_, ?_⟩ <;> exact le_max_of_le_left (by linarith)
  have hR'eq : R' = U.embG k p ρ h⁻¹ * U1 * U.embG k p ρ h := by
    rw [hU1def, LeftFubiniLemmas.embG_inv hhu]
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ (Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh (hembG h hhG)), Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh (hembG h hhG)), Matrix.one_mul]
  have hhinv : h⁻¹ = Hpk k ρ * hᴴ * Hpk k ρ := Formalism.FourierDecayAlt.P.B6.inv_eq_hermitian_form_conjTranspose hhG
  have hR'b : B.gN R' ≤ max cW 0 * B2 * max cW 0 := by
    rw [hR'eq]
    refine (Formalism.FourierDecayAlt.P.B6.gN_mul_le _ _).trans ?_
    refine mul_le_mul ((Formalism.FourierDecayAlt.P.B6.gN_mul_le _ _).trans (mul_le_mul ?_ hU1b (Formalism.FourierDecayAlt.P.B6.gN_nonneg _)
      (le_max_right _ _))) (hWb h hhW).1 (Formalism.FourierDecayAlt.P.B6.gN_nonneg _)
      (mul_nonneg (le_max_right _ _) (le_trans (Formalism.FourierDecayAlt.P.B6.gN_nonneg _) hU1b))
    rw [hhinv]; exact (hWb h hhW).2.1
  have hRneq : U.Rn k p ρ (-x.2) = U.muP k p ρ q⁻¹ * R' * U.muP k p ρ q := by
    rw [hR'def]
    simp only [Matrix.mul_assoc]
    rw [hq1, Matrix.mul_one, ← Matrix.mul_assoc, hq1, Matrix.one_mul]
  have hxRb : ‖x.2‖ ≤ B3 := by
    rw [← norm_neg]
    refine (Formalism.FourierDecayAlt.P.Ux6.norm_le_gN_Rn _).trans ?_
    rw [hRneq]
    refine (Formalism.FourierDecayAlt.P.B6.gN_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (Formalism.FourierDecayAlt.P.B6.gN_nonneg _))
    exact (Formalism.FourierDecayAlt.P.B6.gN_mul_le _ _).trans (mul_le_mul_of_nonneg_left hR'b (Formalism.FourierDecayAlt.P.B6.gN_nonneg _))
  have hhb : ‖x.1.1‖ ≤ max cW 0 :=
    (Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.norm_le_gN x.1.1).trans (hWb h hhW).2.2
  rw [Metric.mem_closedBall, dist_zero_right]
  refine max_le (max_le ?_ ?_) ?_
  · exact hhb.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact hνb.trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact hxRb.trans (le_max_right _ _)
end Formalism.FourierDecayAlt.P.PBQ

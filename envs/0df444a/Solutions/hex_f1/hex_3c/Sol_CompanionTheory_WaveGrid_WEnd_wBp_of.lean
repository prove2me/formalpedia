-- Prove2me | solution 1 for CompanionTheory.WaveGrid.WEnd.wBp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:56:51.722142+00:00
-- url     : https://prove2.me/submissions/a9de125f-b332-40e1-bc24-83f6b884f289

import Definitions.hex_07.hex_7d.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CoefOfOfWsp
import Definitions.hex_25.hex_d7.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PowFourLeRpowNineHalves
import Theorems.hex_df.hex_08.Thm_CompanionTheory_WaveGrid_WEnd_thrX_le_gapY
import Theorems.hex_97.hex_9f.Thm_CompanionTheory_WaveGrid_WEnd_fourth_power_le_gap
import Theorems.hex_2a.hex_ae.Thm_CompanionTheory_WaveGrid_WEnd_cube_le_gap
import Theorems.hex_fe.hex_3e.Thm_CompanionTheory_WaveGrid_WEnd_num_of
import Theorems.hex_8e.hex_a1.Thm_CompanionTheory_WaveGrid_WEnd_bp_max
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_77.hex_95.Thm_CompanionTheory_LimBd_Main_gap_of_box
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_a5.hex_08.Thm_CompanionTheory_WaveGrid_Coef_kfin_wsp
import Theorems.hex_f5.hex_ff.Thm_CompanionTheory_WaveGrid_Coef_thrX_nonneg
import Theorems.hex_d8.hex_a7.Thm_CompanionTheory_WaveGrid_Coef_thr_AB
import Theorems.hex_f3.hex_ba.Thm_CompanionTheory_WaveGrid_Coef_thr_conv
import Theorems.hex_b3.hex_2f.Thm_CompanionTheory_WaveGrid_SpanBall_abs_ball
import Theorems.hex_10.hex_78.Thm_CompanionTheory_WaveGrid_SpanBall_sum_natAbs_le_of_mem_ball
import Theorems.hex_0d.hex_cc.Thm_CompanionTheory_WaveGrid_WAt_coefOf_of_wsp
import Theorems.hex_b9.hex_c2.Thm_CompanionTheory_WaveGrid_WAt_weighted
import Theorems.hex_ce.hex_06.Thm_CompanionTheory_WaveGrid_kDecay_of_gap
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
import Theorems.hex_3a.hex_1e.Thm_Formalism_FourierDecayAlt_P_A6x9_hb3
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_48.hex_ff.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gap
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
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
import Theorems.hex_34.hex_ba.Thm_Formalism_FourierDecayAlt_P_TLA_M2_g1
import Theorems.hex_94.hex_99.Thm_Formalism_FourierDecayAlt_P_TLA_M2_g2
import Theorems.hex_45.hex_38.Thm_Formalism_FourierDecayAlt_P_TLA_M2_g3
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_28.hex_0b.Thm_Formalism_FourierDecayAlt_TL_PT_congr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0d.hex_01.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_cloud
import Theorems.hex_ab.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_node
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_cloud
import Theorems.hex_a3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_node
import Theorems.hex_87.hex_ae.Thm_GlobalTheory_RawTens_lm_coe
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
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
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CCRuleCW.apO_cons
attribute [local simp] CCRuleCW.apO_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_node
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_node
attribute [local simp] GlobalTheory.RawTens.lm_coe
attribute [local simp] NFOne.sg_val
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.WEnd
open MeasureTheory Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.QuantumDeterminants CompanionTheory.WaveGrid CompanionTheory.WaveGrid.SpanBall
open CompanionTheory.WaveGrid.Coef CompanionTheory.WaveGrid.WAt
open CompanionTheory.WaveGrid.MomL (mnr momL)
open CompanionTheory.LimBd.Main (ZuckT ZuckDualT Wsp Box gap_of_box)
open scoped ENNReal
set_option maxHeartbeats 1600000
namespace CompanionTheory.WaveGrid.WEnd
theorem _root_.solution {t : ∀ n : ℕ, (Fin n → Bool) → ℝ} {Ct : ℝ} (hCt : 0 ≤ Ct)
    (ht : ∀ n ε, 1 ≤ n → t n ε ≤ Ct * (n : ℝ) ^ 3) (hZ : ZuckT t) (hZd : ZuckDualT t) (hS : LimSteps)
    (hD : EndDiffW t) (hQ : EndEqW t) (hK : PI.KFinSmooth) (H : In91) (hU : UniqG) (Cb : ℝ) : WBp Cb := by
  intro C Ca hC
  have hC3 : 0 ≤ C / 2 + 6 := by positivity
  obtain ⟨C₁, CA₁, H1⟩ := hD Cb _ 0 1 hC3 le_rfl (by norm_num)
  obtain ⟨C₂, CA₂, H2⟩ := hQ _ 0 1 hC3 le_rfl (by norm_num)
  obtain ⟨c₃, HW⟩ := weighted
  have a1 := abs_nonneg CA₁
  have a2 := abs_nonneg CA₂
  have a3 := abs_nonneg c₃
  have a4 := abs_nonneg Ca
  have a5 : 0 ≤ max (max C₁ C₂) 0 := le_max_right _ _
  refine ⟨4 * |Ca| + max (max C₁ C₂) 0 + (C + 12) * |Ca|, 10 ^ 6 + Ct + |CA₁| + |CA₂| + |c₃| + 100 * |Ca|,
    by positivity, ?_⟩
  intro Cg hCg P Wp Wq _ _ _ _ _ _ _ p f lam b bv j hj a hf hTy hTy' hcl hnd hlamb hbv hg4 hgap hok hT1 hT1' hT hT'
    hcase ha γ hγ hG
  have hk2 : 2 ≤ P.k := p.hl.2.2
  have hlam : IsHCParam lam := by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hf
    exact h
  have hr : (0 : ℝ) ≤ P.r := Nat.cast_nonneg _
  have hkR : (2 : ℝ) ≤ P.k := by exact_mod_cast hk2
  have hY1 := thrX_le_gapY P.k P.r
  have hY2 := fourth_power_le_gap P.k P.r
  have hY3 := cube_le_gap P.k P.r
  have hX0 := thrX_nonneg P.k P.r
  have htn := ht (2 * P.r + P.k + 1) (PI.BesselPeriodGGP.eps48 P.k P.r) (by omega)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((2 * P.r + 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((2 * P.r + P.k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (((P.r + 1) * a : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = gapY P.k P.r := ⟨_, rfl⟩
  have hm' : m = 2 * ((P.r : ℝ) + 1) := by rw [hm]; push_cast; ring
  have hn' : n = 2 * (P.r : ℝ) + P.k + 1 := by rw [hn]; push_cast; ring
  have hm2 : 2 ≤ m := by linarith
  have hmn : m ≤ n := by linarith
  have hm3 : 8 ≤ m ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm2 3)
  have hm34 : m ^ 3 ≤ m ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hm45 : m ^ 4 ≤ m ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hn7 : m ^ 4 ≤ n ^ 7 :=
    (pow_le_pow_left₀ (by linarith) hmn 4).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hn17 : n ≤ n ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have hbvb : bv ≤ b := by
    have h1 := (hnd ⟨P.k, by omega⟩ (by simp)).2
    have h2 := (abs_le.1 (hlamb ⟨P.k, by omega⟩)).1
    linarith
  rw [← hm] at hY2 hg4 ha
  rw [← hn] at hY3 htn hbv
  rw [← hY] at hY1 hY2 hY3 hgap hok
  have ha' : (a : ℝ) ≤ |Ca| * m ^ 3 := ha.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have he0 : 0 ≤ e := he ▸ Nat.cast_nonneg _
  have hem : e ≤ |Ca| * m ^ 4 := by
    rw [he]
    push_cast
    calc ((P.r : ℝ) + 1) * a ≤ m * (|Ca| * m ^ 3) := mul_le_mul (by linarith) ha' (Nat.cast_nonneg _) (by linarith)
      _ = _ := by ring
  have hCg6 : (10 : ℝ) ^ 6 ≤ Cg := by linarith
  have hCn : Cg * m ^ 4 ≤ b := (mul_le_mul_of_nonneg_left hn7 (by linarith)).trans (hbv.trans hbvb)
  have hCn' : 10 ^ 6 * n ^ 7 ≤ bv := (mul_le_mul_of_nonneg_right hCg6 (by linarith)).trans hbv
  have hcm : (10 ^ 6 + 100 * |Ca|) * m ^ 4 ≤ Cg * m ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hCam : 0 ≤ |Ca| * m ^ 4 := mul_nonneg a4 (by linarith)
  have hL : HypLam P.k P.r lam ((|Ca| + 5) * m ^ 4) (Cg * m ^ 4) b :=
    { hc := hlam
      lam_le := hlamb
      c_ge := by linarith
      b_ge_three := by linarith
      b_ge_k := by
        have := mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le (Nat.cast_nonneg P.k : (0 : ℝ) ≤ P.k)
        linarith only [this, hn', hr, hkR, hn17, hCn', hbvb]
      b_ge_c := by linarith
      g_ge := by linarith
      gap := fun s s' hs => by
        have := hg4 s s' (by rw [Fin.lt_def]; omega)
        linarith }
  have hb3 := hL.b_ge_three
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hnb : n ≤ b := by linarith
  have hYall : (10 ^ 6 + Ct + |CA₁| + |CA₂| + |c₃| + 100 * |Ca|) * Y ≤ Cg * Y :=
    mul_le_mul_of_nonneg_right hCg (by linarith)
  have htY : t _ (PI.BesselPeriodGGP.eps48 P.k P.r) ≤ Ct * Y := htn.trans (mul_le_mul_of_nonneg_left hY3 hCt)
  have heY : e ≤ |Ca| * Y := hem.trans (mul_le_mul_of_nonneg_left hY2 a4)
  have p1 : 0 ≤ Ct * Y := mul_nonneg hCt (by linarith)
  have p2 : 0 ≤ |CA₁| * Y := mul_nonneg a1 (by linarith)
  have p3 : 0 ≤ |CA₂| * Y := mul_nonneg a2 (by linarith)
  have p4 : 0 ≤ |c₃| * Y := mul_nonneg a3 (by linarith)
  have p5 : 0 ≤ |Ca| * Y := mul_nonneg a4 (by linarith)
  have q1 : CA₁ * thrX P.k P.r ≤ |CA₁| * Y := mul_le_mul (le_abs_self _) hY1 hX0 a1
  have q2 : CA₂ * thrX P.k P.r ≤ |CA₂| * Y := mul_le_mul (le_abs_self _) hY1 hX0 a2
  have q3 : (|c₃| + 46) * thrX P.k P.r ≤ (|c₃| + 46) * Y := mul_le_mul_of_nonneg_left hY1 (by linarith)
  set q0 : ℕ := (P.r + 1) * a + (P.r + 1) * (40 * (P.r + 1) ^ 2) + (P.r + 1) * (P.r + 2) with hq0
  have hq : 100 * ((q0 : ℝ) + 1) ≤ Cg * m ^ 4 := by
    have e2 : ((P.r : ℝ) + 1) * (40 * ((P.r : ℝ) + 1) ^ 2) = 5 * m ^ 3 := by rw [hm']; ring
    have e3 : ((P.r : ℝ) + 1) * (P.r + 2) ≤ m ^ 3 := by
      rw [hm']
      nlinarith only [hr, mul_nonneg hr hr, mul_nonneg hr (mul_nonneg hr hr)]
    have e4 : (q0 : ℝ) = e + ((P.r : ℝ) + 1) * (40 * ((P.r : ℝ) + 1) ^ 2) + ((P.r : ℝ) + 1) * (P.r + 2) := by
      rw [hq0, he]; push_cast; ring
    rw [e4]
    linarith
  have hq' : Cg * m ^ 4 ≤ Cg * Y := mul_le_mul_of_nonneg_left hY2 (by linarith)
  have hN := num_of (by omega) hlam hTy hcl hnd hlamb hg4 hgap hok hq (hq.trans hq') (hn ▸ hCn')
  have hN' := num_of (by omega) hlam hTy' hcl hnd hlamb hg4 hgap hok hq (hq.trans hq') (hn ▸ hCn')
  obtain ⟨R, hfam⟩ : ∃ R : (Fin (2 * P.r + P.k + 1) → ℤ) → BranchingSupport.Rep P.k P.r, BranchingSupport.IsFam lam q0 R := by
    obtain ⟨H₀, i1, i2, i3, σ, -, -, h1, h2, -⟩ := hf
    exact H.1 P.k P.r lam P.u b bv _ _ q0 { H := H₀, σ := σ } hN ⟨h1, h2⟩
  have H91 := H.2 C hC P Wp Wq p lam b bv _ _ q0 hN hN' hT hT'
  have g1 : n ^ 3 + 1 < Cg * Y - 2 * e := by linarith only [hYall, heY, p1, p2, p3, p4, p5, hY2, hY3, hm3, hm34]
  have g2 : ∀ x d : ℝ, x ≤ |CA₁| * Y + |CA₂| * Y → d ≤ 5 * m ^ 3 →
      t _ (PI.BesselPeriodGGP.eps48 P.k P.r) + x + 3 * d + 1 < Cg * Y - 2 * e := fun x d hx hd => by
    linarith only [hx, hd, htY, hYall, heY, p4, p5, hY2, hm3, hm34]
  have g3 : ∀ d : ℝ, d ≤ 5 * m ^ 3 → e + d ≤ (|Ca| + 5) * m ^ 4 := fun d hd => by linarith only [hd, hem, hm34]
  have g4 : t _ (PI.BesselPeriodGGP.eps48 P.k P.r) + (|c₃| + 46) * thrX P.k P.r + 3 * e + 1 < Cg * Y := by
    linarith only [q3, htY, hYall, heY, p2, p3, p5, hY2, hm3, hm34]
  have g5 : 0 ≤ (|c₃| + 46) * thrX P.k P.r := mul_nonneg (by linarith only [a3]) hX0
  have hTT : b ^ (-(0 * ((2 * P.r + 2 : ℕ) : ℝ))) ≤ P.T * P.T' := by
    rw [zero_mul, neg_zero, Real.rpow_zero]
    exact one_le_mul_of_one_le_of_one_le hT1 hT1'
  have hTq : 1 ≤ TBB.Tq p := by
    unfold TBB.Tq
    rw [p.hP.2.2.2.2.1]
    exact hT1'
  have hp₀ : (((2 * (P.r + 1) : ℕ) : ℕ) : ℝ) ≤ 1 * (3 * ((P.r : ℝ) + 1)) + 1 := by push_cast; linarith
  have hd1 : (((2 * P.r + 2) * (2 * (P.r + 1)) : ℕ) : ℝ) ≤ 5 * m ^ 3 := by
    rw [hm']
    push_cast
    nlinarith only [hr, mul_nonneg hr hr, mul_nonneg hr (mul_nonneg hr hr)]
  have hd2 : (((2 * P.r + 2) * (2 * (P.r + 1)) + (30 * (P.r + 1) ^ 2 + 6) * (P.r + 1) : ℕ) : ℝ) ≤ 5 * m ^ 3 := by
    rw [hm']
    push_cast
    nlinarith only [hr, mul_nonneg hr hr, mul_nonneg hr (mul_nonneg hr hr)]
  have hB : ∀ ν ∈ ball _ ((P.r + 1) * a),
      ∀ F ∈ Wsp P.k P.r Wp Wq (PI.BesselPeriodGGP.eps48 P.k P.r) (fun s => lam s + (ν s : ℝ)),
      ENNReal.ofReal (TBB.Ew p (fun _ => 1) F (P.r + 1) [] γ) ≤
        ENNReal.ofReal (b ^ (max (max C₁ C₂) 0 * ((2 * P.r + 2 : ℕ) : ℝ) ^ 4) *
          max 1 (1 / TBB.Gp p γ) ^ (40 * (P.r + 1) ^ 2)) * TBB.jN2 p F := by
    intro ν hν F hF
    have hν1 : BranchingSupport.n1 ν ≤ (P.r + 1) * a := sum_natAbs_le_of_mem_ball _ ν hν
    have hbox : (fun s => lam s + (ν s : ℝ)) ∈ Box lam e := fun s => by
      rw [he]
      simpa using abs_ball hν s
    have hgν : PI.ZuckTensor.GapAtLeast (PI.BesselPeriodGGP.eps48 P.k P.r) (fun s => lam s + (ν s : ℝ))
        (Cg * Y - 2 * e) := gap_of_box hbox hgap (by linarith only)
    have hDS := hfam ν (hν1.trans (by omega))
    have hexp : ∀ a₁, a₁ ≤ 40 * (P.r + 1) ^ 2 → BigCellDerivativeExpansion p F b (C / 2 + 6) a₁ := fun a₁ ha₁ =>
      (H91 a₁ (R ν) F (coefOf_of_wsp hU hK hgν (hn ▸ g1) (R ν) hDS hF)).1 ν
        (by have := Nat.mul_le_mul_left (P.r + 1) ha₁; omega) hDS
    rcases hcase with ⟨hlen, hDD⟩ | ⟨huu, l, hl1, hlk, hposition⟩
    · have hn₀ : 2 * (2 * (P.r + 1)) + 0 ≤ 40 * (P.r + 1) ^ 2 := by nlinarith only [Nat.zero_le P.r]
      exact bp_max hb1 (le_max_of_le_left (le_max_left _ _)) hn₀ (H1 Wp Wq P p F b _ lam _ _ _ _ _ _ hF hbox
        (g3 _ hd1) hgν (g2 _ _ (by linarith only [q1, p3]) hd1) hL hTy hTy' hTT hTq hlen (by omega) hp₀ hDD (hexp _ hn₀)) γ hγ hG
    · have hn₀ : 2 * (2 * (P.r + 1)) + (30 * (P.r + 1) ^ 2 + 6) ≤ 40 * (P.r + 1) ^ 2 := by nlinarith only [Nat.zero_le P.r]
      exact bp_max hb1 (le_max_of_le_left (le_max_right _ _)) hn₀ (H2 Wp Wq P p F b _ _ l lam _ _ _ _ _ _ hF hbox
        (g3 _ hd2) hgν (g2 _ _ (by linarith only [q2, p2]) hd2) hL hTy huu hTT hTq rfl hl1 hlk (by push_cast; exact hposition) (by omega) hp₀
        (hexp _ hn₀)) γ hγ hG
  obtain ⟨-, -, -, s4, s5, s6, s7⟩ := hS
  have hXA : (|c₃| + 46) * thrX P.k P.r ≤ (|c₃| + 46) * thrX P.k P.r + e := by linarith only [he0]
  have hmain := HW hZ hZd hK s4 s5 s6 s7 P Wp Wq p f _ lam j hj a ((|c₃| + 46) * thrX P.k P.r + e) (Cg * Y)
    (fun γ => ENNReal.ofReal (b ^ (max (max C₁ C₂) 0 * ((2 * P.r + 2 : ℕ) : ℝ) ^ 4) *
      max 1 (1 / TBB.Gp p γ) ^ (40 * (P.r + 1) ^ 2))) hf hgap (by rw [← he]; linarith only [g4, g5, he0])
    (he ▸ kDecay_of_gap hZ P.k P.r _ g5 he0 g4)
    (thr_AB _ _ (by linarith only [a3]) hXA)
    (thr_conv _ _ (by linarith only [le_abs_self c₃]) (by linarith only [a3]) hXA) γ hγ hG hB
  have h00 : BranchingSupport.n1 (0 : Fin (2 * P.r + P.k + 1) → ℤ) ≤ q0 := by simp [BranchingSupport.n1]
  have hDS0 : (R 0).IsDS (PI.BesselPeriodGGP.eps48 P.k P.r) lam := by simpa using hfam 0 h00
  have hcf : BallW.CoefOf (R 0) f := by
    obtain ⟨F₀, hF₀, hF₁⟩ := kfin_wsp hf
    intro l l'
    obtain ⟨s, w, x, y, X, h1, h2, h3⟩ := coefOf_of_wsp hU hK hgap (by rw [← hn]; linarith only [g1, he0]) (R 0) hDS0 hF₀ l l'
    exact ⟨s, w, x, y, X, h1, fun g hg => (hF₁ g hg).symm.trans (h2 g hg), h3⟩
  have hmom := (H91 a (R 0) f hcf).2 j hj (by omega) hDS0
  refine hmain.trans ((mul_le_mul' le_rfl hmom).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have c1 : ((2 * (2 * P.r + P.k + 1) + 1 : ℕ) : ℝ) ^ (2 * ((P.r + 1) * a)) ≤ b ^ (4 * |Ca| * m ^ 5) := by
    have h1 : ((2 * (2 * P.r + P.k + 1) + 1 : ℕ) : ℝ) ≤ b ^ 2 := by
      push_cast
      nlinarith only [hn', hnb, hb3]
    calc _ ≤ (b ^ 2) ^ (2 * ((P.r + 1) * a)) := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
      _ = b ^ (4 * e) := by
        rw [← pow_mul, ← Real.rpow_natCast, he]
        congr 1
        push_cast
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hb1 (by linarith only [hem, mul_le_mul_of_nonneg_left hm45 a4])
  have c2 : b ^ (max (max C₁ C₂) 0 * m ^ 4) ≤ b ^ (max (max C₁ C₂) 0 * m ^ 5) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (mul_le_mul_of_nonneg_left hm45 a5)
  have c3 : b ^ ((C + 12) * m ^ 2 * a) ≤ b ^ ((C + 12) * |Ca| * m ^ 5) := by
    refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
    calc (C + 12) * m ^ 2 * a ≤ (C + 12) * m ^ 2 * (|Ca| * m ^ 3) := mul_le_mul_of_nonneg_left ha' (mul_nonneg (by linarith only [hC]) (sq_nonneg _))
      _ = _ := by ring
  rw [← hm, add_mul _ _ (m ^ 5), add_mul _ _ (m ^ 5), Real.rpow_add hb0, Real.rpow_add hb0]
  calc _ = (((2 * (2 * P.r + P.k + 1) + 1 : ℕ) : ℝ) ^ (2 * ((P.r + 1) * a)) * b ^ (max (max C₁ C₂) 0 * m ^ 4) *
        b ^ ((C + 12) * m ^ 2 * a)) * max 1 (1 / TBB.Gp p γ) ^ (40 * (P.r + 1) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul c1 c2 (by positivity) (by positivity)) c3 (by positivity) (by positivity))
        (by positivity)
end CompanionTheory.WaveGrid.WEnd

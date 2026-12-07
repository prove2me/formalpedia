-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.locB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:36:05.476922+00:00
-- url     : https://prove2.me/submissions/8946da89-2fa9-4982-b872-138a95dbc97e

import Definitions.hex_4d.hex_38.Def_Development_WeilBound_ThetaLifts_LocalTheory_StepFacEq
import Definitions.hex_87.hex_d6.Def_Development_WeilBound_ThetaLifts_LocalTheory_LocBOf
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_d8.hex_70.Thm_GlobalTheory_Cartier_SecMaps_on
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_25.hex_00.Thm_GlobalTheory_IsSaturatedSubmodule_smul_mem_iff
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_0a.hex_b7.Thm_GlobalTheory_Per_IsFact_smul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_62.hex_ad.Thm_GlobalTheory_WeilM_thetaLin_apply
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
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
import Theorems.hex_d2.hex_63.Thm_P2M_PositivityTheory_ThKG_pairV__640b72633b7a
import Theorems.hex_84.hex_5d.Thm_PositivityTheory_ThKF_Std_congr
import Theorems.hex_8b.hex_18.Thm_PositivityTheory_ThKF_ev_of_off
import Theorems.hex_08.hex_89.Thm_PositivityTheory_ThKG_Loc_Cross_symm
import Theorems.hex_84.hex_43.Thm_PositivityTheory_ThKG_Loc_SS_le
import Theorems.hex_45.hex_d2.Thm_PositivityTheory_ThKG_Loc_SS_ne
import Theorems.hex_f4.hex_e0.Thm_PositivityTheory_ThKG_Loc_SS_self
import Theorems.hex_de.hex_e3.Thm_PositivityTheory_ThKG_Loc_Side_cross
import Theorems.hex_80.hex_6c.Thm_PositivityTheory_ThKG_Loc_Side_std
import Theorems.hex_67.hex_2c.Thm_PositivityTheory_ThKG_Loc_admissible_pure_tensor_schwartz
import Theorems.hex_a8.hex_06.Thm_PositivityTheory_ThKG_Loc_admitted_upd
import Theorems.hex_fa.hex_ff.Thm_PositivityTheory_ThKG_Loc_br_of
import Theorems.hex_da.hex_b4.Thm_PositivityTheory_ThKG_Loc_bump_pt
import Theorems.hex_08.hex_8a.Thm_PositivityTheory_ThKG_Loc_coneI_eq
import Theorems.hex_2f.hex_0b.Thm_PositivityTheory_ThKG_Loc_cone_sum
import Theorems.hex_aa.hex_b0.Thm_PositivityTheory_ThKG_Loc_crossM
import Theorems.hex_a4.hex_76.Thm_PositivityTheory_ThKG_Loc_ev_pol
import Theorems.hex_97.hex_d1.Thm_PositivityTheory_ThKG_Loc_ex_p_ne
import Theorems.hex_35.hex_80.Thm_PositivityTheory_ThKG_Loc_fac_cone
import Theorems.hex_b6.hex_0d.Thm_PositivityTheory_ThKG_Loc_fac_ev
import Theorems.hex_8d.hex_63.Thm_PositivityTheory_ThKG_Loc_hasExp_div
import Theorems.hex_87.hex_7d.Thm_PositivityTheory_ThKG_Loc_lams
import Theorems.hex_ff.hex_a8.Thm_PositivityTheory_ThKG_Loc_mem_polData
import Theorems.hex_59.hex_ad.Thm_PositivityTheory_ThKG_Loc_nu_eq
import Theorems.hex_fd.hex_72.Thm_PositivityTheory_ThKG_Loc_nz_pure
import Theorems.hex_2b.hex_a8.Thm_PositivityTheory_ThKG_Loc_one_const
import Theorems.hex_f1.hex_23.Thm_PositivityTheory_ThKG_Loc_prod_w
import Theorems.hex_c5.hex_7d.Thm_PositivityTheory_ThKG_Loc_pt_of
import Theorems.hex_ff.hex_25.Thm_PositivityTheory_ThKG_Loc_pure_mem_so
import Theorems.hex_49.hex_55.Thm_PositivityTheory_ThKG_Loc_pure_smul
import Theorems.hex_22.hex_ae.Thm_PositivityTheory_ThKG_Loc_sideSo
import Theorems.hex_5d.hex_43.Thm_PositivityTheory_ThKG_Loc_sideV
import Theorems.hex_b0.hex_e3.Thm_PositivityTheory_ThKG_Loc_so_le
import Theorems.hex_14.hex_a3.Thm_PositivityTheory_ThKG_Loc_stepFac_eq
import Theorems.hex_08.hex_e6.Thm_PositivityTheory_ThKG_Loc_tens_step
import Theorems.hex_85.hex_b4.Thm_PositivityTheory_ThKG_Loc_vac_sb
import Theorems.hex_81.hex_d8.Thm_PositivityTheory_ThKG_pairV
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeilM.thetaLin_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
namespace PositivityTheory.ThKG.Loc
theorem _root_.solution (H : Hyp) (J : Hyp2) (hC : ConeFacB) (hS : StdB) : LocB' := by
  obtain ⟨e₁, e₂, hC⟩ := hC
  obtain ⟨s, hS⟩ := hS
  refine ⟨e₁, e₂, s, fun F E _ _ _ _ _ σ B a b G G₁ H₀ H' cfg R R₁ e e' he he' K μK μ hK hμK hμ => ?_⟩
  by_cases ex : ¬ ∃ X om om', IsTriple B G X om om'
  · exact ⟨1, one_ne_zero, fun X om om' _ _ _ _ m => absurd ⟨X, om, om', m.triple⟩ ex⟩
  obtain ⟨X₀, om₀, om₀', t₀⟩ := not_not.1 ex
  obtain ⟨ms, hms⟩ := J.meas F E σ B _ G.V' _ _ t₀.base t₀.geo.hV' K hK
  obtain ⟨ei, ev, h1, h2, h3⟩ := he.loc
  have hl : IsEvLoc G.M G₁.M e ei ev := ⟨h1, h2, h3⟩
  obtain ⟨ei', ev', h1', h2', h3'⟩ := he'.loc
  have hl' : IsEvLoc G.M' G₁.M' e' ei' ev' := ⟨h1', h2', h3'⟩
  obtain ⟨κ, hκ, hC⟩ := hC F E σ B a b G G₁ H₀ H' cfg e' ei' ev' he' hl' K μK μ ms hK hμK hμ hms
  obtain ⟨C₁, hC₁, ct₁⟩ := J.ctBZ F E σ B a b G G₁ H₀ H' cfg e he
  obtain ⟨C₂, hC₂, ct₂⟩ := J.ctSC F E σ B a b G G₁ H₀ H' cfg e' he' K μK μ hK hμK hμ
  have key := one_const (ι := Chars F E × Rep σ G.V G.W × Rep σ G.V' G.W × FinMaps F a (b + 2) × Rep σ G₁.V G₁.W ×
      Rep σ G₁.V' G₁.W × FinMaps F a b)
    (fun i => IsMatched B G i.1 i.2.1 i.2.2.1 R i.2.2.2.1 ∧ IsMatched B G₁ i.1 i.2.2.2.2.1 i.2.2.2.2.2.1 R₁ i.2.2.2.2.2.2 ∧
      Below (G.p + G.q))
    (fun i L => IsConeI B G.M' i.2.2.1 ms ei' (shiftB σ H₀ H') i.1.ν ((a - (b + 2)) / 2 + 1) L)
    (fun L c => ∀ f ∈ G.M.Pol B.ψ B.emb, ∀ f' ∈ G.M'.Pol B.ψ B.emb, R.p f = R.p' f' → R₁.p' (L f') = c • R₁.p (ei f))
    (fun i c => ∀ Φ, ∀ Φ' ∈ G.M'.So B.ψ B.τ₁, PolMatch B G i.1 R i.2.2.2.1 Φ Φ' →
      cone B G.M' i.2.2.1 e' K μK μ (shiftB σ H₀ H') i.1.ν ((a - (b + 2)) / 2 + 1) Φ' ∈ G₁.M'.So B.ψ B.τ₁ ∧
        PolMatch B G₁ i.1 R₁ i.2.2.2.2.2.2 ((κ * c * stepFac B i.1 e₁ e₂ s H₀.𝔟 H'.𝔟 (-(((a - (b + 2)) / 2 : ℕ) : ℤ)) *
          charL i.1.ν (i.1.S₀ : Set (Pl F)) ((((a - (b + 2)) / 2 : ℕ) : ℂ) + 1)) • e Φ)
          (cone B G.M' i.2.2.1 e' K μK μ (shiftB σ H₀ H') i.1.ν ((a - (b + 2)) / 2 + 1) Φ')) ?_ ?_ ?_
  · obtain ⟨c, hc, k⟩ := key
    exact ⟨κ * c, mul_ne_zero hκ hc, fun X om om' Rf om₁ om₁' Rf₁ m m₁ bl => k (X, om, om', Rf, om₁, om₁', Rf₁) ⟨m, m₁, bl⟩⟩
  rotate_left
  · rintro ⟨X, om, om', Rf, om₁, om₁', Rf₁⟩ ⟨X', on, on', Rf', on₁, on₁', Rf₁'⟩ L L' ⟨m, -⟩ ⟨m', -⟩ a₁ a₂
    exact coneI_eq (J.runiq F E σ B _ _ _ _ G.M' _ _ _ _ om' on' _ _ _ _ _ (pairV' m.triple) (pairV' m'.triple)
      (hasExp_div m.triple.chars.expα m.triple.chars.expβ) (hasExp_div m'.triple.chars.expα m'.triple.chars.expβ))
      (nu_eq m.triple.chars m'.triple.chars) a₁ a₂
  · rintro ⟨X, om, om', Rf, om₁, om₁', Rf₁⟩ ⟨m, m₁, -⟩ L c c' r r'
    haveI := m₁.real.nontriv
    obtain ⟨f₁, hf₁, n₁⟩ := ex_p_ne m₁.real.quot.onto
    obtain ⟨f, hf, rfl⟩ := (ev_pol hl m.triple.geo.hM m₁.triple.geo.hM ((H.ev0 F E σ B _ _ _ _ G.M _ _ om _ _ _ _ (pairV m.triple) _ G₁.V G₁.W
      H' _ _ G₁.M cfg.eV cfg.hH' m₁.triple.geo.hM).2 e he)).2 f₁ hf₁
    obtain ⟨f', hf', ef⟩ := (sideSo H m).ontoI (R.p f)
    exact smul_left_injective ℂ n₁ ((r f hf f' hf' ef.symm).symm.trans (r' f hf f' hf' ef.symm))
  rintro ⟨X, om, om', Rf, om₁, om₁', Rf₁⟩ ⟨m, m₁, bl⟩
  dsimp only at m m₁ ⊢
  have t := m.triple
  have t₁ := m₁.triple
  have nz : NZ B G₁ om₁ om₁' := (bl F E σ B _ _ G₁ X om₁ om₁' R₁ Rf₁ m₁ (by have := cfg.ep; have := cfg.eq; omega)).2
  have inj := H.inj F E σ B _ _ G₁ X om₁ om₁' R₁ Rf₁ m₁ nz
  have j₁ : Inj B G₁.M om₁ R₁.p Rf₁.p fun _ => SB _ := fun f hf φ a => inj.1 f hf φ a.1 a.2
  have j₂ : Inj B G₁.M' om₁' R₁.p' Rf₁.p' (SS B G₁.M') := fun f hf φ a =>
    inj.2 f hf φ (fun v => SS_le v (a.1 v)) a.2 (Or.inr (SS_self (B := B) (M := G₁.M') ▸ a.1 B.v₁))
  have lev := H.levi F E σ B _ _ G.W G₁.W H' _ _ _ _ t.base t.geo.hW cfg.hH'
  have sp := H.split F E σ B _ _ G X om om' t _ G₁.W H' _ _ cfg.hH'
  have si := H.sinv F E σ B _ _ G X om om' t _ G₁.W H' _ _ cfg.hH'
  have ep := ev_pol hl t.geo.hM t₁.geo.hM ((H.ev0 F E σ B _ _ _ _ G.M _ _ om _ _ _ _ (pairV t) _ G₁.V G₁.W
      H' _ _ G₁.M cfg.eV cfg.hH' t₁.geo.hM).2 e he)
  have evS : ∀ v, ∀ x ∈ SB _, ev v x ∈ SB _ := fun v x hx => (h2 v).2 ▸ Submodule.mem_map_of_mem hx
  have b₁ : Br B G.M om G₁.M om₁ H' X.β ((a : ℝ) / 2) (fun _ => SB _) (fun _ => SB _) e ei ev :=
    br_of lev ep.1 evS (fac_ev hl (fun _ => le_rfl) evS) hC₁ fun f hf φ ad => by
      have hp := mem_polData hf (fun _ => le_rfl) ad
      obtain ⟨⟨fa, fb⟩, h, -⟩ := sp.1 _ hp
      have i := si _ (Or.inl ⟨_, hp, rfl⟩) fa fb h
      exact ⟨fb, h.2.2, fun u hu g => (i.1 u hu g).2, fun z => (i.2 z).2, ct₁ X om om' om₁ om₁' t t₁ _ hp fa fb h⟩
  obtain ⟨L, Λ, u, cI, Lpol, hΛ, hu, cadd, cfac⟩ := hC X om om' om₁ om₁' t t₁
  have fl := J.floc F E σ B a b G G₁ H₀ H' cfg e' ei' ev' he' hl' K ms hK hms X om om' om₁ om₁' t t₁
  have fn := H.fac F E σ B _ _ G X om om' t e₁ e₂ s H₀.𝔟 H'.𝔟 (-(((a - (b + 2)) / 2 : ℕ) : ℤ))
  have hk : κ * ((idealVal X.ν H₀.𝔟 ^ (e₁ : ℤ) * idealVal X.ν H'.𝔟 ^ (e₂ : ℤ) : ℂˣ) : ℂ) *
      charL X.ν (X.S₀ : Set (Pl F)) ((((a - (b + 2)) / 2 + 1) : ℕ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hκ (Units.ne_zero _)) (fn.2 _ (by have := t.geo.eBig; omega))
  have v₁T : B.v₁ ∉ X.T := t.chars.good.1
  have ΛS : ∀ v, ∀ x ∈ SS B G.M' v, Λ v x ∈ SS B G₁.M' v := fun v x hx => by
    by_cases ev₁ : v = B.v₁
    · subst ev₁
      rw [SS_self] at hx ⊢
      refine (Submodule.map_span_le (Λ B.v₁) _ _).2 (fun y hy => Submodule.subset_span ?_) (Submodule.mem_map_of_mem hx)
      rw [(hΛ _ y hy.1).1]; exact fl.2 y hy
    · rw [SS_ne ev₁] at hx ⊢; exact (hΛ v x hx).2
  have hvac : ∀ v, G.M'.vac v ∈ SS B G.M' v → G₁.M'.vac v ∈ SS B G₁.M' v := fun v hv => by
    by_cases ev₁ : v = B.v₁
    · subst ev₁
      have := ΛS _ _ hv
      rw [(hu _ v₁T).2] at this
      exact (Submodule.smul_mem_iff _ (hu _ v₁T).1).1 this
    · rw [SS_ne ev₁]; exact vac_sb t₁.geo.hM' v
  have cf := fac_cone hk hu SS_le ΛS hvac cfac
  have b₂ : Br B G.M' om' G₁.M' om₁' H' X.β ((a : ℝ) / 2) (SS B G.M') (SS B G₁.M') _ L Λ :=
    br_of lev Lpol ΛS cf hC₂ fun f hf φ ad => by
      have hp := mem_polData hf SS_le ad
      have hs := pure_mem_so t.geo.hM' f ad
      obtain ⟨⟨fa, fb⟩, h, -⟩ := sp.2 _ ⟨hp, hs⟩
      have i := si _ (Or.inr ⟨_, hp, Or.inl hs, rfl⟩) fa fb h
      exact ⟨fb, h.2.2, fun u hu g => (i.1 u hu g).2, fun z => (i.2 z).2, ct₂ X om om' om₁ om₁' t t₁ _ ⟨hp, hs⟩ fa fb h⟩
  have co := (H.coinv F E σ B _ _ G X om om' R Rf m).1 _ t.chars.good
  have aug : ∀ x ∈ SB _, ∀ y ∈ SB _, Rf.p' B.v₁ x = Rf.p' B.v₁ y → Rf₁.p' B.v₁ (Λ B.v₁ x) = Rf₁.p' B.v₁ (Λ B.v₁ y) := by
    intro x hx y hy exy
    have : augAt om' B.v₁ ≤ LinearMap.ker (Rf₁.p' B.v₁ ∘ₗ Λ B.v₁) := Submodule.span_le.2 (by
      rintro _ ⟨g, hg, φ, hφ, φ₁, hφ₁, ac, rfl⟩
      show Rf₁.p' B.v₁ (Λ B.v₁ (φ₁ - φ)) = 0
      refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => ?_
      have := fl.1 g hg φ hφ φ₁ hφ₁ ac (l ∘ₗ Rf₁.p' B.v₁) fun z hz => by
        show l (Rf₁.p' B.v₁ z) = 0
        rw [(m₁.fin.inv' B.v₁ hz : Rf₁.p' B.v₁ z = 0), map_zero]
      rw [← (hΛ _ _ hφ).1, ← (hΛ _ _ hφ₁).1] at this
      rw [map_sub, map_sub, map_sub]; exact sub_eq_zero.2 this)
    have z : Rf₁.p' B.v₁ (Λ B.v₁ (x - y)) = 0 := this ((co.2.1 _ (sub_mem hx hy)).1 (by rw [map_sub, exy, sub_self]))
    rwa [map_sub, map_sub, sub_eq_zero] at z
  have sph₁ : ∀ v ∉ X.T, Rf₁.p' v (G₁.M'.vac v) ≠ 0 := fun v hv => (m₁.fin.sph v hv).1 ▸ (m₁.fin.sph v hv).2
  have std := fun v (hv : v ∈ X.T) => hS F E σ B a b G G₁ H₀ H' cfg e ei ev e' ei' ev' he hl he' hl' K ms hK hms X om om' R Rf om₁ om₁'
    R₁ Rf₁ m m₁ ⟨v, t.chars.sub hv⟩ hv
  have wne : ∀ v ∈ X.T, wT B X s (-(((a - (b + 2)) / 2 : ℕ) : ℤ)) v ≠ 0 := by
    have := fn.1
    rw [stepFac_eq t.chars.sub] at this
    exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul this)
  have std' : ∀ v ∈ X.T, ∃ φ ∈ SB _, ∃ φ' ∈ SB _, Rf.p v φ = Rf.p' v φ' ∧ Rf₁.p v (ev v φ) ≠ 0 ∧
      Rf₁.p' v (Λ v φ') = wT B X s (-(((a - (b + 2)) / 2 : ℕ) : ℤ)) v • Rf₁.p v (ev v φ) := fun v hv => by
    obtain ⟨φ, hφ, φ', hφ', x, y, z⟩ := std v hv
    exact ⟨φ, hφ, φ', hφ', x, y, by rw [(hΛ v _ hφ').1, wT, dif_pos (t.chars.sub hv)]; exact z⟩
  haveI := m₁.real.nontriv
  have pt₁ : Pt B G.M (fun _ => SB _) R₁.p Rf₁.p ei ev := by
    refine pt_of ?_ X.T (fun v hv => ?_) fun v hv => ⟨vac_sb t.geo.hM v, by rw [(h2 v).1]; exact (m₁.fin.sph v hv).2⟩
    · obtain ⟨f₁, hf₁, n₁⟩ := ex_p_ne m₁.real.quot.onto
      obtain ⟨f, hf, rfl⟩ := ep.2 f₁ hf₁
      exact ⟨f, hf, n₁⟩
    · obtain ⟨φ, hφ, -, -, -, y, -⟩ := std' v hv
      exact ⟨φ, hφ, y⟩
  have pt₂ : Pt B G.M' (SS B G.M') R₁.p' Rf₁.p' L Λ := by
    refine pt_of ?_ (insert B.v₁ X.T) (fun v hv => ?_) fun v hv => ?_
    · obtain ⟨Φ, hΦ, n0⟩ := nz.2
      refine bump_pt H (pairV' t₁) (sideSo H m₁) (H.dense F E σ B _ _ _ _ _ _ _ om' _ _ _ _ (pairV' t)) Lpol
        (nz_pure (sideSo H m₁) _ ?_ hΦ.2 n0)
        (J.bumpB F E σ B a b G G₁ H₀ H' cfg e' ei' ev' he' hl' K ms hK hms X om om' om₁ om₁' t t₁ L cI)
      rintro _ ⟨f, φ, x, y, z, rfl⟩
      refine ⟨f, φ, ⟨fun v => ?_, y⟩, rfl⟩
      by_cases ev₁ : v = B.v₁
      · subst ev₁; rw [SS_self]; exact Submodule.subset_span z
      · rw [SS_ne ev₁]; exact x v
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · obtain ⟨x, hx, ex⟩ := co.2.2.1 B.τ₁ (Rf.p' _ (G.M'.vac B.v₁))
        refine ⟨x, by rw [SS_self]; exact Submodule.subset_span hx, ?_⟩
        rw [aug x hx.1 _ (vac_sb t.geo.hM' _) ex, (hu _ v₁T).2, map_smul]
        exact smul_ne_zero (hu _ v₁T).1 (sph₁ _ v₁T)
      · obtain ⟨φ, -, φ', hφ', -, y, z⟩ := std' v hv
        exact ⟨φ', by rwa [SS_ne fun e => v₁T (e ▸ hv)], z ▸ smul_ne_zero (wne v hv) y⟩
    · rw [Finset.mem_insert, not_or] at hv
      refine ⟨by rw [SS_ne hv.1]; exact vac_sb t.geo.hM' v, ?_⟩
      rw [(hu _ hv.2).2, map_smul]
      exact smul_ne_zero (hu _ hv.2).1 (sph₁ _ hv.2)
  obtain ⟨li, lf, e1, e2, i1, i2⟩ := lams (sideV H m) (sideV H m₁) b₁ j₁ pt₁ (sideV H m).cross (sideV H m₁).cross cfg.hH' t₁.geo.hW
  obtain ⟨li', lf', e1', e2', i1', i2'⟩ := lams (sideSo H m) (sideSo H m₁) b₂ j₂ pt₂ (crossM m) (crossM m₁) cfg.hH' t₁.geo.hW
  have e3 : ∀ v, ∀ x ∈ SB _, lf' v (Rf.p' v x) = Rf₁.p' v (Λ v x) := fun v x hx => by
    by_cases ev₁ : v = B.v₁
    · subst ev₁
      obtain ⟨y, hy, ey⟩ := (sideSo H m).onto _ (Rf.p' _ x)
      rw [← ey, e2' _ y hy, aug y (SS_le _ hy) x hx ey]
    · exact e2' v x (by rwa [SS_ne ev₁])
  have ty : StepTy G G₁ X X.β ((a : ℝ) / 2) := Or.inl ⟨rfl, rfl, cfg.ep, cfg.eq, rfl, rfl⟩
  obtain ⟨c, hc⟩ := J.inf F E σ B _ _ _ _ G G₁ X om om' om₁ om₁' R Rf R₁ Rf₁ H' _ _ _ _ m m₁ ty cfg.hH' li li' i1 i1' (by
    obtain ⟨f, hf, -, -, n, -⟩ := pt₁
    rintro rfl
    exact n (e1 f hf).symm)
  have hw : ∀ v, lf' v = (if v ∈ X.T then wT B X s (-(((a - (b + 2)) / 2 : ℕ) : ℤ)) v else u v) • lf v := fun v => by
    split_ifs with hv
    · obtain ⟨φ, hφ, φ', hφ', x, y, z⟩ := std' v hv
      obtain ⟨k, hk⟩ := J.ram F E σ B _ _ _ _ G G₁ X om om' om₁ om₁' R Rf R₁ Rf₁ H' _ _ _ _ m m₁ ty cfg.hH' v hv _ _ (i2 v) (i2' v)
        fun h => y (by rw [← e2 v φ hφ, h]; rfl)
      have := e3 v φ' hφ'
      rw [z, hk, ← x, LinearMap.smul_apply, e2 v φ hφ] at this
      rw [hk, smul_left_injective ℂ y this]
    · refine J.unr F E σ B _ _ _ _ G G₁ X om om' om₁ om₁' R Rf R₁ Rf₁ H' _ _ _ _ m m₁ ty cfg.hH' v hv _ _ (i2 v) (i2' v) _ ?_
      rw [e2 v _ (vac_sb t.geo.hM v), (m.fin.sph v hv).1, e3 v _ (vac_sb t.geo.hM' v), (hu v hv).2, map_smul, (h2 v).1,
        (m₁.fin.sph v hv).1]
  refine ⟨L, c, ?_, cI, fun f hf f' hf' x => by rw [← e1' f' hf', hc, ← x, LinearMap.smul_apply, e1 f hf], fun Φ Φ' hΦ' pm => ⟨?_, ?_⟩⟩
  · obtain ⟨f, hf, -, -, n, -⟩ := pt₂
    rintro rfl
    exact n (by rw [← e1' f hf, hc, zero_smul]; rfl)
  · clear pm
    induction hΦ' using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨f, φ, x, y, z, rfl⟩ := h
      have ad : admitted G.M' (SS B G.M') φ := ⟨fun v => by
        by_cases ev₁ : v = B.v₁
        · subst ev₁; rw [SS_self]; exact Submodule.subset_span z
        · rw [SS_ne ev₁]; exact x v, y⟩
      obtain ⟨k, ψ, -, aψ, -, w⟩ := cf φ ad B.v₁
      have := w f _ (ad.1 _)
      rw [Function.update_eq_self] at this
      rw [this]
      exact Submodule.smul_mem _ _ (pure_mem_so t₁.geo.hM' _ (aψ.upd (ΛS _ _ (ad.1 _))))
    | zero =>
      have := cadd 0 (zero_mem _) 0 (zero_mem _) 1
      simp only [smul_zero, add_zero, one_smul, left_eq_add] at this
      rw [this]; exact zero_mem _
    | add x y hx hy ix iy =>
      have := cadd x (so_le t.geo.hM' hx) y (so_le t.geo.hM' hy) 1
      rw [one_smul, one_smul] at this
      rw [this]; exact add_mem ix iy
    | smul k x hx ix =>
      have z := cadd 0 (zero_mem _) 0 (zero_mem _) 1
      simp only [smul_zero, add_zero, one_smul, left_eq_add] at z
      have := cadd 0 (zero_mem _) x (so_le t.geo.hM' hx) k
      rw [zero_add, z, zero_add] at this
      rw [this]; exact Submodule.smul_mem _ _ ix
  · obtain ⟨T, hT, n, n', f, φ, f', φ', a1, a2, rfl, rfl, tm⟩ := pm
    have pne : (∏ v ∈ T \ X.T, u v) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v hv => (hu v (Finset.mem_sdiff.1 hv).2).1
    set k₀ := κ * ((idealVal X.ν H₀.𝔟 ^ (e₁ : ℤ) * idealVal X.ν H'.𝔟 ^ (e₂ : ℤ) : ℂˣ) : ℂ) *
      charL X.ν (X.S₀ : Set (Pl F)) ((((a - (b + 2)) / 2 + 1) : ℕ) : ℂ) with hk₀
    set K₀ := κ * c * stepFac B X e₁ e₂ s H₀.𝔟 H'.𝔟 (-(((a - (b + 2)) / 2 : ℕ) : ℤ)) *
      charL X.ν (X.S₀ : Set (Pl F)) ((((a - (b + 2)) / 2 : ℕ) : ℂ) + 1) with hK₀
    refine ⟨T, hT, n, n', fun i => K₀ • ei (f i), fun i v => ev v (φ i v), fun j => ((∏ v ∈ T \ X.T, u v)⁻¹ * k₀) • L (f' j),
      fun j v => if v ∈ T then Λ v (φ' j v) else G₁.M'.vac v,
      fun i => ⟨Submodule.smul_mem _ _ (ep.1 _ (a1 i).1), fun v => evS v _ ((a1 i).2.1 v), fun v hv => by beta_reduce; rw [(a1 i).2.2 v hv, (h2 v).1]⟩,
      fun j => ⟨Submodule.smul_mem _ _ (Lpol _ (a2 j).1), fun v => ?_, fun v hv => if_neg hv⟩, ?_, ?_, ?_⟩
    · beta_reduce
      split_ifs
      exacts [(hΛ v _ ((a2 j).2.1 v)).2, vac_sb t₁.geo.hM' v]
    · rw [map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [h3 _ _ (a1 i).2.1 (ev_of_off (a1 i).2.2), pure_smul]
    · rw [cone_sum cadd _ fun j => admissible_pure_tensor_schwartz t.geo.hM' _ ⟨(a2 j).2.1, ev_of_off (a2 j).2.2⟩]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pure_smul, mul_smul, ← cfac T hT _ _ (a2 j).2.1 (a2 j).2.2, inv_smul_smul₀ pne]
    · have := tens_step li lf c (fun v => if v ∈ X.T then wT B X s (-(((a - (b + 2)) / 2 : ℕ) : ℤ)) v else u v) _
        (fun i v => Rf.p v (φ i v)) _ (fun j v => Rf.p' v (φ' j v)) tm ((∏ v ∈ T \ X.T, u v)⁻¹ * k₀)
      have ek : (∏ v ∈ T \ X.T, u v)⁻¹ * k₀ * c *
          ∏ v ∈ T, (if v ∈ X.T then wT B X s (-(((a - (b + 2)) / 2 : ℕ) : ℤ)) v else u v) = K₀ := by
        rw [prod_w hT, hK₀, hk₀, stepFac_eq t.chars.sub]
        push_cast
        field_simp
      rw [ek] at this
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (this.trans (Finset.sum_congr rfl fun j _ => ?_))
      · rw [map_smul, e1 _ (a1 i).1]
        congr 2; funext v; exact (e2 v _ ((a1 i).2.1 v)).symm
      · rw [map_smul, ← e1' _ (a2 j).1, hc, LinearMap.smul_apply]
        congr 2; funext v
        beta_reduce
        rw [if_pos v.2, ← e3 v _ ((a2 j).2.1 v), hw v, LinearMap.smul_apply]
end PositivityTheory.ThKG.Loc

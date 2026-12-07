-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.genB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:53.154358+00:00
-- url     : https://prove2.me/submissions/5835f4b8-dc84-4a6c-b004-a4f4bf3b5283

import Definitions.hex_b8.hex_70.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_FormYx
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_46.hex_40.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_BumpAOf
import Theorems.hex_b3.hex_a2.Thm_PositivityTheory_ThKG_Loc_Bump_bA_r
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_29.hex_28.Thm_GlobalTheory_AdelicU_Supp_compFin_singleTens_self
import Theorems.hex_2a.hex_e7.Thm_GlobalTheory_AdelicU_Supp_compInf_singleTens
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_e6.hex_25.Thm_GlobalTheory_Cusp_Cocompact_integrable
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_c8.hex_55.Thm_GlobalTheory_VacAny_at_add
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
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
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_26.hex_97.Thm_P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf
import Theorems.hex_e5.hex_c7.Thm_P2M_PositivityTheory_ThKCT_Fr_mat_cancel__cecfde4c9867
import Theorems.hex_a4.hex_af.Thm_PositivityTheory_ThKEst_lcsc_UA
import Theorems.hex_e0.hex_df.Thm_PositivityTheory_ThKG_Loc_Bump_Dec_integrable
import Theorems.hex_96.hex_b6.Thm_PositivityTheory_ThKG_Loc_Bump_FT_scale
import Theorems.hex_31.hex_aa.Thm_PositivityTheory_ThKG_Loc_Bump_IsLift_ch
import Theorems.hex_ee.hex_86.Thm_PositivityTheory_ThKG_Loc_Bump_IsLift_eq
import Theorems.hex_2b.hex_8f.Thm_PositivityTheory_ThKG_Loc_Bump_archDict_of
import Theorems.hex_87.hex_a3.Thm_PositivityTheory_ThKG_Loc_Bump_archHeis_of
import Theorems.hex_e6.hex_55.Thm_PositivityTheory_ThKG_Loc_Bump_at_Yv
import Theorems.hex_25.hex_94.Thm_PositivityTheory_ThKG_Loc_Bump_at_add
import Theorems.hex_9d.hex_da.Thm_PositivityTheory_ThKG_Loc_Bump_at_mul
import Theorems.hex_40.hex_29.Thm_PositivityTheory_ThKG_Loc_Bump_at_mulVec
import Theorems.hex_4c.hex_41.Thm_PositivityTheory_ThKG_Loc_Bump_at_smul2
import Theorems.hex_00.hex_68.Thm_PositivityTheory_ThKG_Loc_Bump_at_vv
import Theorems.hex_86.hex_32.Thm_PositivityTheory_ThKG_Loc_Bump_bA_inc
import Theorems.hex_cd.hex_86.Thm_PositivityTheory_ThKG_Loc_Bump_bA_smul
import Theorems.hex_b6.hex_1f.Thm_PositivityTheory_ThKG_Loc_Bump_bet_le
import Theorems.hex_3c.hex_b4.Thm_PositivityTheory_ThKG_Loc_Bump_ch_add
import Theorems.hex_88.hex_1c.Thm_PositivityTheory_ThKG_Loc_Bump_cont_bet
import Theorems.hex_30.hex_07.Thm_PositivityTheory_ThKG_Loc_Bump_cont_xi
import Theorems.hex_10.hex_ce.Thm_PositivityTheory_ThKG_Loc_Bump_conv
import Theorems.hex_dd.hex_3b.Thm_PositivityTheory_ThKG_Loc_Bump_coreB
import Theorems.hex_81.hex_5a.Thm_PositivityTheory_ThKG_Loc_Bump_decomp
import Theorems.hex_4d.hex_f9.Thm_PositivityTheory_ThKG_Loc_Bump_exists_FT_ne
import Theorems.hex_4f.hex_28.Thm_PositivityTheory_ThKG_Loc_Bump_form_yx
import Theorems.hex_bf.hex_88.Thm_PositivityTheory_ThKG_Loc_Bump_heisenberg_action_add_of_orthogonal
import Theorems.hex_24.hex_c1.Thm_PositivityTheory_ThKG_Loc_Bump_mix_un
import Theorems.hex_79.hex_64.Thm_PositivityTheory_ThKG_Loc_Bump_nm_pos
import Theorems.hex_43.hex_a8.Thm_PositivityTheory_ThKG_Loc_Bump_nu_eq
import Theorems.hex_1e.hex_28.Thm_PositivityTheory_ThKG_Loc_Bump_om_rho
import Theorems.hex_82.hex_ee.Thm_PositivityTheory_ThKG_Loc_Bump_om_sch
import Theorems.hex_1c.hex_0c.Thm_PositivityTheory_ThKG_Loc_Bump_pi_beta
import Theorems.hex_38.hex_47.Thm_PositivityTheory_ThKG_Loc_Bump_pr_bet
import Theorems.hex_fe.hex_bc.Thm_PositivityTheory_ThKG_Loc_Bump_prp_pim
import Theorems.hex_f1.hex_35.Thm_PositivityTheory_ThKG_Loc_Bump_pv_opI
import Theorems.hex_96.hex_d4.Thm_PositivityTheory_ThKG_Loc_Bump_pv_rho
import Theorems.hex_f3.hex_f5.Thm_PositivityTheory_ThKG_Loc_Bump_pv_sch
import Theorems.hex_8b.hex_9d.Thm_PositivityTheory_ThKG_Loc_Bump_rationalWeight_eq_mul_norm_pow
import Theorems.hex_73.hex_05.Thm_PositivityTheory_ThKG_Loc_Bump_rationalWeight_ne_zero
import Theorems.hex_bc.hex_b0.Thm_PositivityTheory_ThKG_Loc_Bump_rho_comm
import Theorems.hex_b1.hex_9b.Thm_PositivityTheory_ThKG_Loc_Bump_rho_zero
import Theorems.hex_59.hex_67.Thm_PositivityTheory_ThKG_Loc_Bump_sig_pt
import Theorems.hex_82.hex_43.Thm_PositivityTheory_ThKG_Loc_Bump_sy_vv
import Theorems.hex_84.hex_e0.Thm_PositivityTheory_ThKG_Loc_Bump_un_e
import Theorems.hex_a0.hex_02.Thm_PositivityTheory_ThKG_Loc_Bump_un_e_smul
import Theorems.hex_f1.hex_4d.Thm_PositivityTheory_ThKG_Loc_Bump_xi_ne
import Theorems.hex_ab.hex_a0.Thm_PositivityTheory_ThKG_Tow_Levi_cA_cA
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_73.hex_92.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_integrable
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
attribute [local simp] GlobalTheory.AdelicU.Supp.compFin_singleTens_self
attribute [local simp] GlobalTheory.AdelicU.Supp.compInf_singleTens
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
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
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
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
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
attribute [local simp] P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKCT PositivityTheory.ThKCT.Fr PositivityTheory.ThKF
open scoped ComplexConjugate RealInnerProductSpace
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {B : Base F E}
set_option maxHeartbeats 400000
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution (hA : ArchOp) (hE : EiDense) (hS : ArchSlice) {M : Model σ X W} {M₁ : Model σ X₁ W₁} {χX χW om om₁ r s r' s' r₁ s₁ r₁' s₁'}
    (hP : IsPair B M χX χW om r s r' s') (hP₁ : IsPair B M₁ χX χW om₁ r₁ s₁ r₁' s₁') {H : Plane E n n₁} {H' : Plane E d d₁} {i j i' j'}
    (hH : H.IsAdapted σ B X X₁ i j) (hH' : H'.IsAdapted σ B W W₁ i' j') {e ei ev} (he : IsEv B M M₁ H.ι H'.ι (isoB H H') e)
    (hv : IsEvLoc M M₁ e ei ev) {rX rW} (hm : Mix2 H H' χX χW rX rW om om₁ e) {K : Subgroup (UA σ X.J)} {m : LocMeas K}
    (hK : IsStab B K) (hm' : m.Is) {ν : Chr F E} (hc : Continuous ν) {κ : InfinitePlace F → ℕ} (hν : HasExp B.emb ν fun w => κ w)
    {z : ℕ} (hχ : ∀ t, χW t = ν t) (hκ : ∀ w, 2 * z < κ w)
    {L} (hL : IsConeI B M om m ei (shiftB σ H H') ν (z + 1) L) {l : SInf F _ →L[ℂ] ℂ} (hl0 : l ≠ 0)
    (hl : ∀ g ∈ UAt σ X₁ (evI F), ∀ f f₁ : SInf F _, Acts (evI F) (om₁ (g, 1)) f f₁ → l f₁ = l f) : ∃ f, l (L f) ≠ 0 := by
  by_contra hn
  push Not at hn
  have cfg : Cfg B M M₁ H H' e (shiftB σ H H') :=
    ⟨hP.base, ⟨_, _, hP.herm⟩, ⟨_, _, hP.skew⟩, ⟨_, _, hP₁.herm⟩, ⟨_, _, hP₁.skew⟩, hP.good, hP₁.good, ⟨_, _, hH⟩, ⟨_, _, hH'⟩, Or.inr ⟨he, rfl⟩⟩
  obtain ⟨lift, hlf⟩ := archDict_of F E σ B hP.base
  obtain ⟨hcp, hin, hsl⟩ := hS F E σ B n d n₁ d₁ X W X₁ W₁ M M₁ H H' e _ ei ev cfg hv lift hlf K m hK hm' _ _ om _ _ _ _ hP
  obtain ⟨f₀, hf₀⟩ := hE F E σ B n d n₁ d₁ X W X₁ W₁ M M₁ H H' e _ ei ev cfg hv l hl0
  obtain ⟨-, i1, i2⟩ := PositivityTheory.ThKEst.lcsc_UA σ X.J
  haveI : BorelSpace (UA σ X.J) := ⟨rfl⟩
  haveI : CompactSpace (kAt K (evI F)) := isCompact_iff_compactSpace.1 hcp
  haveI := hm'.ki
  obtain ⟨c₀, hc₀, hcv⟩ := conv hlf hν m.xi hm'.xi
  have hU : ∀ k ∈ kAt K (evI F), k ∈ UAt σ X (evI F) := fun k hk => (hin k hk).1
  have hG := hP.good
  have hG₁ := hP₁.good
  have sch := (archHeis_of F E σ B n d X W M hP.base).1
  have yx : form σ X.J H.y H.x = 1 := by simpa using form_yx hP.base (ε := 1) (by simpa using hP.herm.herm) hH.xy
  have yx' : form σ W.J H'.y H'.x = -1 := by simpa using form_yx hP.base (ε := -1) (by simpa using hP.skew.skew) hH'.xy
  have hprp := prp_pim (cont_xi hlf H.x (kAt K (evI F))) (xi_ne hlf hH.xy) 1
  have val : ∀ (u) (_ : At (evI F) u) (k : kAt K (evI F)) f, l (ei (opI (fun Φ => M.co.rho B.ψ u (om (k.1, 1) Φ)) f)) =
      unp M₁ l (e (M.co.rho B.ψ u (om (k.1, 1) (PV M f)))) := fun u hu k f => by
    rw [← pv_opI hA hP hu (hU _ k.2), un_e hG hG₁ hv]
  have omv : ∀ (k : kAt K (evI F)) f, ∃ g, om (k.1, 1) (PV M f) = PV M g := fun k f =>
    ⟨_, ((pv_opI hA hP (u := 0) (fun a _ => smul_zero a) (hU _ k.2) f).trans (rho_zero _ _ _)).symm⟩
  have om1 : ∀ Φ, om (((1 : kAt K (evI F)) : UA σ X.J), 1) Φ = Φ := fun Φ => by
    change om 1 Φ = Φ
    rw [map_one]; rfl
  have sh : ∀ c, lift c • shiftB σ H H' 1 = Matrix.vecMulVec (lift c • incV F H.y) (incV F H'.x) := fun c => by
    rw [shiftB, Units.val_one, map_one, one_smul, Matrix.smul_vecMulVec]
  have cj : Continuous fun p : kAt K (evI F) × (InfinitePlace F → ℂ) => (p.1, star p.2) := by fun_prop
  let a : SInf F _ → kAt K (evI F) × (InfinitePlace F → ℂ) → ℂ := fun f p =>
    l (ei (opI (fun Φ => M.co.rho B.ψ (lift (star p.2) • shiftB σ H H' 1) (om (p.1.1, 1) Φ)) f))
  have hac : ∀ f, Continuous (a f) := fun f => by
    have := (hsl f l).1.comp cj
    exact this
  have had : ∀ f, Dec (a f) := fun f N => let ⟨C, hC⟩ := (hsl f l).2.1 N; ⟨C, fun k c => by have := hC k (star c); rw [norm_star] at this; exact this⟩
  have ha : ∀ f k c, a f (k, c) =
      unp M₁ l (e (M.co.rho B.ψ (Matrix.vecMulVec (lift (star c) • incV F H.y) (incV F H'.x)) (om (k.1, 1) (PV M f)))) :=
    fun f k c => by rw [← sh]; exact val _ (at_smul2 (hlf.supp _) _) k f
  have zero : ∀ f, ∫ k, ∫ c, a f (k, c) * r0 κ z c ∂volume ∂m.ki = 0 := fun f => by
    have h1 := (hsl f l).2.2 ν (z + 1) hc (by omega) L hL
    rw [hn] at h1
    have h2 : ∀ k : kAt K (evI F), _ = c₀ * ∫ c, a f (k, c) * r0 κ z c := fun k => hcv z (fun c => a f (k, c))
      (fun t => l (ei (opI (fun Φ => M.co.rho B.ψ (realAd F 1 • shiftB σ H H' t) (om (k.1, 1) Φ)) f))) fun t => by
        simp only [a, shiftB, Units.val_one, map_one, one_smul]
        rw [← smul_assoc, hlf.eq (hlf.part _).1 (c := star fun w => piInf (B.emb w) t.1) fun w => by
          rw [(hlf.part _).2, hlf.conj]; rfl]
    simp only [h2] at h1
    rw [integral_const_mul] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hc₀
  clear_value a
  clear hsl val hcv
  have hac1 : ∀ f, Continuous fun c => a f (1, c) := fun f => (hac f).comp (Continuous.prodMk_right 1)
  have sy0 : ∀ x x' : Fin n → AE F E, sy σ X W (Matrix.vecMulVec x (incV F H'.x)) (Matrix.vecMulVec x' (incV F H'.x)) = 0 := fun x x' => by
    rw [sy_vv, bA_inc, hH'.xx]; simp
  have kill : ∀ U (b : AE F E) y, ∀ Φ ∈ schA F _, e (M.co.rho B.ψ (Matrix.vecMulVec (incM F H.ι *ᵥ U + b • incV F H.x + y) (incV F H'.x)) Φ) =
      e (M.co.rho B.ψ (Matrix.vecMulVec y (incV F H'.x)) Φ) := fun U b y Φ hΦ => by
    rw [Matrix.add_vecMulVec, Matrix.add_vecMulVec, add_assoc, ← Matrix.add_vecMulVec, heisenberg_action_add_of_orthogonal M B.ψ (sy0 _ _),
      he.inv _ (Or.inr ⟨_, rfl⟩) _ (sch _ _ hΦ), Matrix.add_vecMulVec, heisenberg_action_add_of_orthogonal M B.ψ (sy0 _ _),
      he.inv _ (Or.inl ⟨b • incV F H'.x, by rw [Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]⟩) _ (sch _ _ hΦ)]
  have l0 : lift 0 = 0 := (hlf.eq (fun u _ => smul_zero u) fun w => map_zero _).symm
  obtain ⟨t₀, ht₀⟩ := exists_FT_ne (a := fun c => a f₀ (1, c)) (hac1 f₀)
    ((had f₀).integrable 1 (hac1 f₀)) (by
      rw [ha, om1, star_zero, l0, zero_smul, Matrix.zero_vecMulVec, rho_zero, un_e hG hG₁ hv]; exact hf₀)
  obtain ⟨f, hf⟩ := pv_rho hP.base hG (at_vv (at_smul2 (hlf.supp (1 - t₀)) (incV F H.x)) (incV F H'.y)) f₀
  have h11 : FT (fun c => a f (1, c)) 1 ≠ 0 := by
    refine fun h => ht₀ (Eq.trans ?_ h)
    rw [FT, FT]
    congr 1; funext c
    obtain ⟨f₂, hf₂⟩ := pv_rho hP.base hG (at_vv (at_smul2 (hlf.supp (star c)) (incV F H.y)) (incV F H'.x)) f₀
    rw [ha, ha, om1, om1, ← hf, rho_comm, hf₂, un_e_smul hG hG₁ hv l _ (pv_rho hP.base hG (at_vv (at_smul2 (hlf.supp _) _) _) f₂),
      he.inv _ (Or.inl ⟨lift (1 - t₀) • incV F H'.y, by rw [Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]⟩) _ (pv_sch hG f₂),
      ← mul_assoc]
    congr 1
    rw [sy_vv, bA_smul, bA_inc, bA_inc, yx, hH'.xy, map_one, mul_one, mul_one, ← mul_neg,
      hlf.ch (hlf.supp _) (x := c) (y := t₀ - 1) fun w => by
        rw [map_mul, map_neg, hlf.conj, hlf.pi, hlf.pi]; simp <;> ring, ← ch_add]
    congr 1
    simp only [pr, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by simp; ring
  haveI : SecondCountableTopology (kAt K (evI F)) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  haveI : FirstCountableTopology (kAt K (evI F)) := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
  obtain ⟨D, hD⟩ := bet_le (cont_xi hlf H.x (kAt K (evI F)))
  refine coreB m.ki hprp κ z hκ (hac f) (had f) (FT (fun c => a f (1, c)) 1)⁻¹ _ (cont_bet (cont_xi hlf H.x _)) D hD (pr_bet _)
    (fun p hp => ?_) fun η => ?_
  · obtain ⟨hne, t, ht, ht', hk⟩ := sig_pt hlf hH.xy hU p hp
    obtain ⟨e1, e2⟩ := nu_eq hlf hν ht
    simp only [ht'] at e1 e2
    obtain ⟨hmx, U, b, hy⟩ := mix_un hA hP hP₁ hH hv hm hl (hU _ p.1.2) hk
    have k2 : ∀ c, a f (p.1, c) = (χW t : ℂ) * (((absE F E t : ℝ) ^ rX : ℝ) : ℂ) * a f (1, p.2 * c) := fun c => by
      rw [ha, ha, ← mat_cancel' p.1.1 (lift (star c) • incV F H.y), ← om_rho hP _ _ _ (pv_sch hG f), om1,
        hmx _ (pv_rho hP.base hG (at_vv (at_mulVec (at_smul2 (hlf.supp _) _)) _) f), Matrix.mulVec_smul, hy, smul_add, smul_add,
        ← Matrix.mulVec_smul, smul_smul, smul_smul, kill _ _ _ _ (pv_sch hG f),
        hlf.eq (at_mul (hlf.supp (star c)) (cA σ t.1)) (c := star (p.2 * c)) fun w => by
          rw [map_mul, hlf.pi, hlf.conj, ht']; simp [mul_comm]]
    have k4 : FT (fun c => a f (p.1, c)) p.2 =
        (χW t : ℂ) * (((absE F E t : ℝ) ^ rX : ℝ) : ℂ) * (((nm p.2 : ℝ) : ℂ)⁻¹ * FT (fun c => a f (1, c)) 1) := by
      have := FT_scale ((had f).integrable 1 (hac1 f)) hne p.2
      rw [show p.2 * p.2⁻¹ = 1 from funext fun w => mul_inv_cancel₀ (hne w)] at this
      rw [← this, FT, FT, ← integral_const_mul]
      congr 1; funext c; rw [k2]; ring
    have hp' := nm_pos hne
    have hp'' : ((nm p.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp'.ne'
    have hr := rationalWeight_ne_zero κ 0 hne
    have k3 : FT (fun c => a f (p.1, c)) p.2 * ((r0 κ z p.2)⁻¹ * ((nm p.2 : ℝ) : ℂ)⁻¹) * (FT (fun c => a f (1, c)) 1)⁻¹ =
        (((nm p.2) ^ rX * (nm p.2 ^ (z + 2))⁻¹ : ℝ) : ℂ) := by
      rw [k4, rationalWeight_eq_mul_norm_pow κ z p.2, hχ, e1, e2]
      change r0 κ 0 p.2 * (((nm p.2) ^ rX : ℝ) : ℂ) * _ * _ * _ = _
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
      have h11' : FT (fun c => a f (1, c)) 1 * (FT (fun c => a f (1, c)) 1)⁻¹ = 1 := mul_inv_cancel₀ h11
      have hr' : r0 κ 0 p.2 * (r0 κ 0 p.2)⁻¹ = 1 := mul_inv_cancel₀ hr
      generalize (((nm p.2) ^ rX : ℝ) : ℂ) = A
      generalize FT (fun c => a f (1, c)) 1 = T at h11'
      rw [mul_inv, pow_add, mul_inv, ← inv_pow _ 2]
      linear_combination (A * ((nm p.2 : ℝ) : ℂ)⁻¹ ^ 2 * (((nm p.2 : ℝ) : ℂ) ^ z)⁻¹) * (T * T⁻¹ * hr' + h11')
    rw [k3, Complex.ofReal_re]
    positivity
  · obtain ⟨g, hg⟩ := pv_rho hP.base hG (at_vv (at_Yv hlf (X := X) η) (incV F H'.x)) f
    refine Eq.trans ?_ (zero g)
    congr 1; funext k; congr 1; funext c; congr 1
    obtain ⟨U, b, hy⟩ := decomp hP.base hP.herm hH (mat k.1 *ᵥ Yv X B lift η)
    have hat : At (evI F) (cA σ (bA σ X.J (incV F H.x) (mat k.1 *ᵥ Yv X B lift η))) := by
      rw [← at_iff.1 (at_mulVec (g := mat k.1) (at_Yv hlf (X := X) η)), ← algebraMap_smul (AE F E), bA_r, map_mul,
        PositivityTheory.ThKG.Tow.Levi.cA_cA hP.base.cm, ← Algebra.smul_def]
      exact (hlf.part _).1
    rw [ha, ha, ← hg, om_rho hP _ _ _ (pv_sch hG f), ← heisenberg_action_add_of_orthogonal M B.ψ (sy0 _ _), ← Matrix.add_vecMulVec, hy, add_comm (lift _ • _),
      add_assoc, kill _ _ _ _ (om_sch hP _ (pv_sch hG f)), ← add_smul,
      ← hlf.eq (at_add hat (hlf.supp (star c))) (c := star (c + bet (xi B H.x) (k, η))) fun w => by
        rw [map_add, hlf.pi, hlf.conj, pi_beta hlf hP.herm]; simp [add_comm]]
end PositivityTheory.ThKG.Loc.Bump

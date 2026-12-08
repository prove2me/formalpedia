-- Prove2me | solution 1 for UpperTheory.TP.W.etaProdK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:41:24.293676+00:00
-- url     : https://prove2.me/submissions/a795ab16-b641-4f3c-b432-e76df4a75dee

import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_8f.hex_48.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaC
import Definitions.hex_3e.hex_3a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepBS
import Definitions.hex_75.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_EtaProdK
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_f5.hex_3a.Thm_Formalism_HermitianLatticeCounting_P_exists_half
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_b7.hex_66.Thm_Formalism_L2_Col_IsUnifW_irreducible
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_0b.hex_10.Thm_GlobalTheory_EtaProduct_proj_three
import Theorems.hex_d6.hex_d5.Thm_GlobalTheory_EtaSignReal_eq_signToCircle
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_73.hex_b6.Thm_GlobalTheory_FockCompare_RealChart_adele_tensor_ext
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_ef.hex_f7.Thm_GlobalTheory_HeckeLiftsCompare_exists_local
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_51.hex_fe.Thm_GlobalTheory_HeckeProduct_localIdele_snd_self
import Theorems.hex_e4.hex_bf.Thm_GlobalTheory_HeisLineF_cAF_cAF
import Theorems.hex_56.hex_cd.Thm_GlobalTheory_HermitianGauss_mem_pts
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_IdemModTwo_exists_local
import Theorems.hex_f9.hex_09.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InertSphericalIndices_HasResC_zero
import Theorems.hex_10.hex_32.Thm_GlobalTheory_InertTrivial_proj_val
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_84.hex_84.Thm_GlobalTheory_LFun_eq_of_not_isSplit
import Theorems.hex_f2.hex_38.Thm_GlobalTheory_LFun_normSign_localIdele
import Theorems.hex_16.hex_e6.Thm_GlobalTheory_LFun_not_mem_normGroup_of_inert
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_cb.hex_9e.Thm_GlobalTheory_LFun_valued_complMap
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_d3.hex_14.Thm_GlobalTheory_NormSum_VacInt_exists_half
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_31.hex_d2.Thm_GlobalTheory_SplitDetCharF_adele_tensor_ext
import Theorems.hex_f3.hex_ff.Thm_GlobalTheory_SplitDetCharF_sig_invol
import Theorems.hex_74.hex_a1.Thm_GlobalTheory_SplitFlip_IsUnif_irreducible
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_b0.hex_a0.Thm_GlobalTheory_SplitInvFormF_cAF_cAF
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_bb.hex_df.Thm_GlobalTheory_SymplSkew_cAF_cAF
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_b6.hex_ef.Thm_GlobalTheory_UnitarySwap_SelfDual_add
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_62.hex_ad.Thm_GlobalTheory_WeilM_thetaLin_apply
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_13.hex_4c.Thm_Neutral_B1_localIdele_snd_self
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
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
import Theorems.hex_79.hex_3a.Thm_PI_VolStabSW_HasDens_add
import Theorems.hex_d2.hex_75.Thm_PositivityTheory_ThKW_AutEtaA_eta_real
import Theorems.hex_f3.hex_2d.Thm_PositivityTheory_ThKW_AutEtaA_ev_alg
import Theorems.hex_7b.hex_12.Thm_PositivityTheory_ThKW_AutEtaA_ev_fin
import Theorems.hex_ec.hex_00.Thm_PositivityTheory_ThKW_AutEtaA_ev_rI
import Theorems.hex_fa.hex_dd.Thm_PositivityTheory_ThKW_AutEtaA_exists_half
import Theorems.hex_02.hex_e4.Thm_PositivityTheory_ThKW_AutEtaA_infPart_fin
import Theorems.hex_3d.hex_6d.Thm_PositivityTheory_ThKW_AutEtaA_infPart_rI
import Theorems.hex_12.hex_ae.Thm_PositivityTheory_ThKW_AutEtaA_int_iff
import Theorems.hex_38.hex_6e.Thm_PositivityTheory_ThKW_AutEtaA_isSplit_of_not_fx
import Theorems.hex_98.hex_6b.Thm_PositivityTheory_ThKW_AutEtaA_not_sq_of_fx
import Theorems.hex_8f.hex_99.Thm_PositivityTheory_ThKW_AutEtaA_piInf_inc
import Theorems.hex_52.hex_fe.Thm_PositivityTheory_ThKW_AutEtaA_rI_mul_fin
import Theorems.hex_a1.hex_3c.Thm_PositivityTheory_ThKW_AutEtaA_sq_of_split
import Theorems.hex_69.hex_55.Thm_PositivityTheory_ThKW_AutEtaA_wv_apply
import Theorems.hex_9c.hex_68.Thm_PositivityTheory_ThKW_AutEtaA_wv_inc
import Theorems.hex_d2.hex_04.Thm_PositivityTheory_ThKW_LatB_liftF_tmul
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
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
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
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
attribute [local simp] GlobalTheory.HermitianGauss.mem_pts
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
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
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeilM.thetaLin_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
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
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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


section
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
open Formalism.IndefR.LiftF Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory.ThKW PositivityTheory.ThKW.AutEtaA
namespace UpperTheory.TP.W
section Abstract
variable {E : Type} [Field E] [NumberField E]
private theorem lam_absNorm_eq_psi_mul_sqrt {G : Type} [CommGroup G]
    (w : HeightOneSpectrum (𝓞 E) → G →* WithZero (Multiplicative ℤ)) (ψ : G →* Circle)
    (lam : ℕ →* ℂ)
    (h1 : ∀ y, (∀ Q, w Q y = 1) → ψ y = 1)
    (h3 : ∀ P : HeightOneSpectrum (𝓞 E), ∃ z, w P z = WithZero.exp (-1 : ℤ) ∧ (∀ Q, Q ≠ P → w Q z = 1) ∧
      lam (Ideal.absNorm P.asIdeal) = (ψ z : ℂ) * (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ))
    (I : Ideal (𝓞 E)) : I ≠ 0 → ∀ y : G,
      (∀ Q : HeightOneSpectrum (𝓞 E),
        w Q y = WithZero.exp (-((UniqueFactorizationMonoid.normalizedFactors I).count Q.asIdeal : ℤ))) →
      lam (Ideal.absNorm I) = (ψ y : ℂ) * (Real.sqrt (Ideal.absNorm I) : ℂ) := by
  induction I using UniqueFactorizationMonoid.induction_on_prime
  next =>
    intro h
    exact absurd rfl h
  next x hx =>
    intro _ y hy
    have hy1 : ψ y = 1 := by
      apply h1
      intro Q
      rw [hy Q, UniqueFactorizationMonoid.normalizedFactors_of_isUnit hx]
      simp
    rw [Ideal.isUnit_iff.mp hx, Ideal.absNorm_top, hy1]
    simp
  next a p ha hp ih =>
    intro _ y hy
    let P : HeightOneSpectrum (𝓞 E) := ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    obtain ⟨z, hzP, hzQ, hzl⟩ := h3 P
    have hzl' : lam (Ideal.absNorm p) = (ψ z : ℂ) * (Real.sqrt (Ideal.absNorm p) : ℂ) := hzl
    have hfac : UniqueFactorizationMonoid.normalizedFactors (p * a) =
        p ::ₘ UniqueFactorizationMonoid.normalizedFactors a := by
      rw [UniqueFactorizationMonoid.normalizedFactors_mul hp.ne_zero ha,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hp.irreducible, normalize_eq]
      rfl
    have key := ih ha (z⁻¹ * y) (by
      intro Q
      rw [map_mul, map_inv, hy Q, hfac]
      by_cases hQ : Q = P
      · have hc : Multiset.count Q.asIdeal (p ::ₘ UniqueFactorizationMonoid.normalizedFactors a) =
            Multiset.count Q.asIdeal (UniqueFactorizationMonoid.normalizedFactors a) + 1 := by
          rw [hQ]
          exact Multiset.count_cons_self _ _
        rw [hc, hQ, hzP, ← WithZero.exp_neg, ← WithZero.exp_add]
        congr 1
        push_cast
        ring
      · have hne : Q.asIdeal ≠ p := fun h => hQ (HeightOneSpectrum.ext h)
        rw [Multiset.count_cons_of_ne hne, hzQ Q hQ]
        simp)
    have hy' : y = z * (z⁻¹ * y) := (mul_inv_cancel_left z y).symm
    rw [map_mul Ideal.absNorm, map_mul lam, hzl', key]
    conv_rhs => rw [hy', map_mul, Circle.coe_mul]
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    push_cast
    ring
private theorem hom_fix_all {G : Type} [CommGroup G]
    (w : HeightOneSpectrum (𝓞 E) → G →* WithZero (Multiplicative ℤ)) (i : Eˣ →* G) (ψ : G →* Circle)
    (lam : ℕ →* ℂ) (hi : ∀ Q k, w Q (i k) = Q.valuation E (k : E))
    (h1 : ∀ y, (∀ Q, w Q y = 1) → ψ y = 1)
    (h3 : ∀ P : HeightOneSpectrum (𝓞 E), ∃ z, w P z = WithZero.exp (-1 : ℤ) ∧ (∀ Q, Q ≠ P → w Q z = 1) ∧
      lam (Ideal.absNorm P.asIdeal) = (ψ z : ℂ) * (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ))
    (u : 𝓞 E) (k : Eˣ) (hk : (k : E) = u) :
    lam (Ideal.absNorm (Ideal.span {u})) = (ψ (i k) : ℂ) * (Real.sqrt (Ideal.absNorm (Ideal.span {u})) : ℂ) := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact k.ne_zero (by simpa using hk)
  have hI : Ideal.span {u} ≠ (0 : Ideal (𝓞 E)) := by
    simpa [Ideal.zero_eq_bot] using hu
  refine lam_absNorm_eq_psi_mul_sqrt w ψ lam h1 h3 (Ideal.span {u}) hI (i k) ?_
  intro Q
  rw [hi, hk, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_if_neg _ hu,
    Ideal.count_associates_factors_eq hI Q.isPrime Q.ne_bot]
end Abstract
section Local
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem infPart_lift (w : Af F ⊗[F] E) : infPartF F E (PositivityTheory.ThKW.LatB.liftF F E w) = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a t =>
    rw [PositivityTheory.ThKW.LatB.liftF_tmul]
    simp only [infPartF, fstA, pairA, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    erw [Algebra.TensorProduct.map_tmul]
    exact TensorProduct.zero_tmul _ _
  | add x y hx hy => simp [map_add, hx, hy]
private theorem finPart_lift (w : Af F ⊗[F] E) : finPartF F E (PositivityTheory.ThKW.LatB.liftF F E w) = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a t =>
    rw [PositivityTheory.ThKW.LatB.liftF_tmul]
    simp only [finPartF, sndA, pairA, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    erw [Algebra.TensorProduct.map_tmul]
    rfl
  | add x y hx hy => simp [map_add, hx, hy]
private theorem finPart_rI : finPartF F E (rI F E) = 0 := by
  simp only [finPartF, rI, sndA, pairA, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  erw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.map_tmul]
  exact TensorProduct.zero_tmul _ _
private theorem exists_local (P : HeightOneSpectrum (𝓞 E)) :
    ∃ z : (AEF F E)ˣ, wv F E P z = WithZero.exp (-1 : ℤ) ∧ ∀ Q, Q ≠ P → wv F E Q z = 1 := by
  obtain ⟨u0, hu0⟩ : ∃ u0 : (HeightOneSpectrum.adicCompletion E P)ˣ,
      Valued.v (u0 : HeightOneSpectrum.adicCompletion E P) = WithZero.exp (-1 : ℤ) :=
    ⟨_, Formalism.L2.Host.unif_spec P⟩
  set a1 := Neutral.B1.finiteSingle E P (u0 : HeightOneSpectrum.adicCompletion E P) with ha1
  set a2 := Neutral.B1.finiteSingle E P ((u0⁻¹ : (HeightOneSpectrum.adicCompletion E P)ˣ) :
    HeightOneSpectrum.adicCompletion E P) with ha2
  have ha : a1 * a2 = 1 := by
    rw [ha1, ha2, ← map_mul, Units.mul_inv, map_one]
  set b1 := (finAdEquiv F E).symm a1 with hb1
  set b2 := (finAdEquiv F E).symm a2 with hb2
  have hb : b1 * b2 = 1 := by
    rw [hb1, hb2, ← map_mul, ha, map_one]
  have key : ∀ c : Af F ⊗[F] E, infPartF F E (rI F E + PositivityTheory.ThKW.LatB.liftF F E c) = 1 ∧
      finPartF F E (rI F E + PositivityTheory.ThKW.LatB.liftF F E c) = c := fun c =>
    ⟨by rw [map_add, infPart_rI, infPart_lift, add_zero], by rw [map_add, finPart_rI, finPart_lift, zero_add]⟩
  have h12 : (rI F E + PositivityTheory.ThKW.LatB.liftF F E b1) * (rI F E + PositivityTheory.ThKW.LatB.liftF F E b2) = 1 := by
    apply sub_eq_zero.mp
    apply GlobalTheory.SplitDetCharF.adele_tensor_ext
    · rw [map_sub, map_mul, (key b1).1, (key b2).1, map_one, mul_one, sub_self]
    · rw [map_sub, map_mul, (key b1).2, (key b2).2, hb, map_one, sub_self]
  have hev : ∀ Q, ev F E Q (rI F E + PositivityTheory.ThKW.LatB.liftF F E b1) = evalV E Q a1 := by
    intro Q
    show evalV E Q (finAdEquiv F E (finPartF F E (rI F E + PositivityTheory.ThKW.LatB.liftF F E b1))) = _
    rw [(key b1).2, hb1, RingEquiv.apply_symm_apply]
  refine ⟨⟨rI F E + PositivityTheory.ThKW.LatB.liftF F E b1, rI F E + PositivityTheory.ThKW.LatB.liftF F E b2, h12,
    by rw [mul_comm, h12]⟩, ?_, ?_⟩
  · rw [wv_apply]
    show Valued.v (ev F E P (rI F E + PositivityTheory.ThKW.LatB.liftF F E b1)) = _
    rw [hev, ha1]
    show Valued.v ((RestrictedProduct.mulSingle (fun w => HeightOneSpectrum.adicCompletionIntegers E w) P
      (u0 : HeightOneSpectrum.adicCompletion E P)) P) = _
    rw [RestrictedProduct.mulSingle_eq_same]
    exact hu0
  · intro Q hQ
    rw [wv_apply]
    show Valued.v (ev F E Q (rI F E + PositivityTheory.ThKW.LatB.liftF F E b1)) = _
    rw [hev, ha1]
    show Valued.v ((RestrictedProduct.mulSingle (fun w => HeightOneSpectrum.adicCompletionIntegers E w) P
      (u0 : HeightOneSpectrum.adicCompletion E P)) Q) = _
    rw [RestrictedProduct.mulSingle_eq_of_ne (h := hQ), map_one]
end Local
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem eq_zero_of_infPart_zero_of_ev_zero (w : AEF F E) (h0 : infPartF F E w = 0)
    (hQ : ∀ Q : HeightOneSpectrum (𝓞 E), ev F E Q w = 0) : w = 0 := by
  apply GlobalTheory.SplitDetCharF.adele_tensor_ext w h0
  apply (finAdEquiv F E).injective
  rw [map_zero]
  apply RestrictedProduct.ext
  intro Q
  exact hQ Q
private theorem ev_algebraMap_pairA_eq_ite {σ : E →ₐ[F] E} (hcm : IsCMExt F E σ) {θ : E} {d : 𝓞 F}
    (hd : (d : F) ≠ 0) (hθ : σ θ = -θ) (hθ2 : θ * θ = algebraMap F E d)
    (hb : ∀ x : E, ∃ u w : F, x = u • 1 + w • θ) {ι : Af F}
    (hι : ∀ v : HeightOneSpectrum (𝓞 F), (evalV F v ι = 1 ∧ IsSquare (algebraMap F (Fv F v) d)) ∨
      (evalV F v ι = 0 ∧ ¬ IsSquare (algebraMap F (Fv F v) d))) (Q : HeightOneSpectrum (𝓞 E)) :
    ev F E Q (algebraMap (AF F) (AEF F E) (pairA F 0 ι)) = if Fx σ Q then 0 else 1 := by
  rw [ev_fin]
  rcases hι (HeightOneSpectrum.under (𝓞 F) Q) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hf : ¬ Fx σ Q := fun hf => not_sq_of_fx hcm hd hθ hθ2 hb hf h2
    rw [if_neg hf, h1, map_one]
  · have hf : Fx σ Q := by
      by_contra hf
      exact h2 (sq_of_split hcm hd hθ hθ2 hb (isSplit_of_not_fx hcm hf))
    rw [if_pos hf, h1, map_zero]
private theorem exists_idele_eta_neg_one_at_place {σ : E →ₐ[F] E} (hcm : IsCMExt F E σ) {θ : E} {d : 𝓞 F}
    (hd : (d : F) ≠ 0) (hθ : σ θ = -θ) (hθ2 : θ * θ = algebraMap F E d)
    (hb : ∀ x : E, ∃ u w : F, x = u • 1 + w • θ)
    (hun : Algebra.Unramified (𝓞 F) (𝓞 E)) {η : (AEF F E)ˣ →* Circle} (h2 : ResEtaF η 1)
    (P : HeightOneSpectrum (𝓞 E)) (hP : Fx σ P) :
    ∃ z : (AEF F E)ˣ, wv F E P z = WithZero.exp (-1) ∧ (∀ Q, Q ≠ P → ev F E Q z = 1) ∧
      infPartF F E z = 1 ∧ η z = -1 := by
  set v := HeightOneSpectrum.under (𝓞 F) P with hv
  have hns : ¬ Formalism.MainNotions.SchurIrreducible.IsSplit (E := E) v := fun hs =>
    not_sq_of_fx hcm hd hθ hθ2 hb hP (sq_of_split hcm hd hθ hθ2 hb hs)
  have hunr : Formalism.MainNotions.SchurIrreducible.IsUnram (E := E) v := by
    intro P' _
    haveI := hun
    haveI := P'.isPrime
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  set π := Formalism.L2.Host.atFin v (Formalism.L2.Host.unif v) with hπdef
  have hπ : Formalism.L2.Host.IsUnifAt v π := Formalism.L2.Host.unif_spec v
  have hπv : Valued.v (π : HeightOneSpectrum.adicCompletion F v) = WithZero.exp (-1) := hπ
  refine ⟨idFF F E (Neutral.B1.localIdele F v π), ?_, ?_, ?_, ?_⟩
  · rw [wv_apply]
    show Valued.v (ev F E P (algebraMap (AF F) (AEF F E) (↑(Neutral.B1.localIdele F v π)))) = _
    rw [ev_alg]
    have hsn : (sndA F (↑(Neutral.B1.localIdele F v π) : AF F)) v = (π : Fv F v) :=
      Neutral.B1.localIdele_snd_self F v π
    rw [hsn, valued_complMap _ π.ne_zero, hπv, hunr P rfl, pow_one]
  · intro Q hQ
    show ev F E Q (algebraMap (AF F) (AEF F E) (↑(Neutral.B1.localIdele F v π))) = 1
    rw [ev_alg]
    have hne : HeightOneSpectrum.under (𝓞 F) Q ≠ v := fun h => hQ (eq_of_not_isSplit hns h rfl)
    have h1 : (sndA F (↑(Neutral.B1.localIdele F v π) : AF F)) (HeightOneSpectrum.under (𝓞 F) Q) = 1 := by
      show (RestrictedProduct.mulSingle (fun w => HeightOneSpectrum.adicCompletionIntegers F w) v
        (π : HeightOneSpectrum.adicCompletion F v)) (HeightOneSpectrum.under (𝓞 F) Q) = 1
      rw [RestrictedProduct.mulSingle_eq_of_ne (h := hne)]
    rw [h1, map_one]
  · show infPartF F E (algebraMap (AF F) (AEF F E) (↑(Neutral.B1.localIdele F v π))) = 1
    simp only [infPartF, fstA, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    erw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.map_tmul]
    rfl
  · obtain ⟨⟨η', hη'⟩, hall⟩ := h2
    haveI : Algebra.IsQuadraticExtension F E := ⟨hcm.2.2.1⟩
    rw [hall η' hη', pow_one, GlobalTheory.EtaSignReal.eq_signToCircle η' hη', MonoidHom.comp_apply,
      normSign_localIdele]
    have hnm := not_mem_normGroup_of_inert hcm.2.2.1 hns hunr hπ
    simp [GlobalTheory.QuadSymbol.eta, hnm, GlobalTheory.IdeleNormChar.signToCircle]
set_option maxHeartbeats 1000000 in

private theorem eta_prod_all {σ : E →ₐ[F] E} {B : Base F E} (hcm : IsCMExt F E σ)
    (hun : Algebra.Unramified (𝓞 F) (𝓞 E)) {η : (AEF F E)ˣ →* Circle}
    (h1 : IsHeckeCharF η) (h2 : ResEtaF η 1) (h3 : HasExp B.emb η (fun _ => 1)) (h4 : UnramInert σ η)
    {lam : ℕ →* ℂ} (hlam : GoodNorm (sgOF σ) lam) {κ : (AEF F E)ˣ →* Circle} (hκ : IsKap σ lam κ) :
    ∃ ε, IsHalfF σ ε ∧ ∀ (x : E) (k : ℕ), x ≠ 0 → (k : ℚ) = |Algebra.norm ℚ x| → ∀ y : (AEF F E)ˣ,
      (y : AEF F E) = (ε + cAF σ ε) * incAF F E x + (1 - (ε + cAF σ ε)) →
        ∃ r : ℝ, 0 < r ∧ ((η * κ) y : ℂ) * lam k * ∏ v, tauB B v x = r := by
  obtain ⟨θ, d, ε, ι, hd, hθ, hθ2, hbasis, hidem, horth, hfin, hsum, hι, hsplit⟩ := exists_half hcm
  refine ⟨ε, ⟨hidem, horth, hfin, hsplit⟩, ?_⟩
  intro x k hx hk y hy
  have hinv : ∀ a : AEF F E, cAF σ (cAF σ a) = a :=
    GlobalTheory.HeisLineF.cAF_cAF σ (GlobalTheory.SplitDetCharF.sig_invol hcm)
  set s := ε + cAF σ ε with hs_def
  have hss : s * s = s := by
    have h1 : cAF σ ε * cAF σ ε = cAF σ ε := by rw [← map_mul, hidem]
    have h2 : cAF σ ε * ε = 0 := by rw [mul_comm, horth]
    linear_combination hidem + horth + h1 + h2
  have hrs : rI F E * s = 0 := by rw [hsum]; exact rI_mul_fin ι
  have hrr : rI F E * rI F E = rI F E := rI_idem
  have hg : (1 - rI F E - s) * (1 - rI F E - s) = 1 - rI F E - s := by
    linear_combination hrr + hss + 2 * hrs
  have evs : ∀ Q, ev F E Q s = if Fx σ Q then 0 else 1 := by
    intro Q
    rw [hsum]
    exact ev_algebraMap_pairA_eq_ite hcm hd hθ hθ2 hbasis hι Q
  have infs : infPartF F E s = 0 := by rw [hsum]; exact infPart_fin ι
  have hev_proj : ∀ (e : AEF F E) (he : e * e = e) (t : (AEF F E)ˣ) Q,
      ev F E Q ↑(GlobalTheory.InertTrivial.proj e he t) = ev F E Q e * ev F E Q t + (1 - ev F E Q e) := by
    intro e he t Q
    rw [GlobalTheory.InertTrivial.proj_val, map_add, map_mul, map_sub, map_one]
  have hinf_proj : ∀ (e : AEF F E) (he : e * e = e) (t : (AEF F E)ˣ),
      infPartF F E ↑(GlobalTheory.InertTrivial.proj e he t) = infPartF F E e * infPartF F E t + (1 - infPartF F E e) := by
    intro e he t
    rw [GlobalTheory.InertTrivial.proj_val, map_add, map_mul, map_sub, map_one]
  have evg : ∀ Q, ev F E Q (1 - rI F E - s) = if Fx σ Q then 1 else 0 := by
    intro Q
    rw [map_sub, map_sub, map_one, ev_rI, evs]
    split_ifs <;> ring
  have infg : infPartF F E (1 - rI F E - s) = 0 := by
    rw [map_sub, map_sub, map_one, infPart_rI, infs]
    ring
  have hsplit_g : ∀ e, IsSplitIdemF σ e → e * (1 - rI F E - s) = 0 := by
    intro e he
    obtain ⟨he1, he2, v, εv, ⟨α, hα, -, -⟩, hsum'⟩ := id he
    have hee : e = e * algebraMap (AF F) (AEF F E) εv := by
      rw [← hsum', mul_add, he1, he2, add_zero]
    have hinfe : infPartF F E e = 0 := by
      rw [hee, map_mul, hα, infPart_fin, mul_zero]
    have her : e * rI F E = 0 := by
      apply eq_zero_of_infPart_zero_of_ev_zero
      · rw [map_mul, hinfe, zero_mul]
      · intro Q
        rw [map_mul, ev_rI, mul_zero]
    have hes : e * s = e := by
      rcases hsplit e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hc : cAF σ ε * e = 0 := by
          calc cAF σ ε * e = cAF σ (ε * cAF σ e) := by rw [map_mul, hinv]
            _ = 0 := by rw [h2, map_zero]
        rw [hs_def, mul_add, mul_comm e ε, h1, mul_comm e (cAF σ ε), hc, add_zero]
      · have hc : cAF σ ε * e = e := by
          calc cAF σ ε * e = cAF σ (ε * cAF σ e) := by rw [map_mul, hinv]
            _ = e := by rw [h2, hinv]
        rw [hs_def, mul_add, mul_comm e ε, h1, mul_comm e (cAF σ ε), hc, zero_add]
    linear_combination -her - hes
  let sgn : (AEF F E)ˣ →* Circle := η.comp (GlobalTheory.InertTrivial.proj (1 - rI F E - s) hg)
  have hint : ∀ t' : (AEF F E)ˣ, (∀ Q, Fx σ Q → wv F E Q t' = 1) →
      finPartF F E ↑(GlobalTheory.InertTrivial.proj (1 - rI F E - s) hg t') ∈ intAEF F E := by
    intro t' ht'
    rw [int_iff]
    intro Q
    rw [hev_proj, evg]
    split_ifs with hQ
    · simp only [one_mul, sub_self, add_zero]
      rw [← wv_apply, ht' Q hQ]
    · simp
  have hsgn1 : ∀ t : (AEF F E)ˣ, (∀ Q, Fx σ Q → wv F E Q t = 1) → sgn t = 1 := by
    intro t ht
    show η (GlobalTheory.InertTrivial.proj (1 - rI F E - s) hg t) = 1
    apply h4
    · rw [hinf_proj, infg]
      ring
    · intro e he
      rw [GlobalTheory.InertTrivial.proj_val]
      linear_combination ((t : AEF F E) - 1) * hsplit_g e he
    · exact hint t ht
    · rw [← map_inv]
      apply hint
      intro Q hQ
      rw [map_inv, ht Q hQ, inv_one]
  have hpsi : ∀ (u : 𝓞 E) (k' : Eˣ), (k' : E) = u → lam (Ideal.absNorm (Ideal.span {u})) =
      ((κ * sgn) (Units.map ↑(incAF F E) k') : ℂ) * (Real.sqrt (Ideal.absNorm (Ideal.span {u})) : ℂ) := by
    intro u k' hk'
    refine hom_fix_all (fun Q => wv F E Q) (Units.map ↑(incAF F E)) (κ * sgn) lam
      (fun Q k => wv_inc Q k) ?_ ?_ u k' hk'
    · intro t ht
      rw [MonoidHom.mul_apply, hκ.ker t (fun Q _ => ht Q), hsgn1 t (fun Q _ => ht Q), one_mul]
    · intro P
      by_cases hP : Fx σ P
      · obtain ⟨z, hzP, hzQ, hzinf, hηz⟩ := exists_idele_eta_neg_one_at_place hcm hd hθ hθ2 hbasis hun h2 P hP
        have hzQ' : ∀ Q, Q ≠ P → wv F E Q z = 1 := by
          intro Q hQ
          rw [wv_apply, hzQ Q hQ, map_one]
        refine ⟨z, hzP, hzQ', ?_⟩
        have hκz : κ z = 1 := hκ.ker z (fun Q hQ => hzQ' Q (fun h => hQ (h ▸ hP)))
        have hpz : GlobalTheory.InertTrivial.proj (1 - rI F E - s) hg z = z := by
          apply Units.ext
          rw [GlobalTheory.InertTrivial.proj_val]
          apply sub_eq_zero.mp
          apply eq_zero_of_infPart_zero_of_ev_zero
          · simp only [map_sub, map_add, map_mul, map_one, infPart_rI, infs, hzinf]
            ring
          · intro Q
            simp only [map_sub, map_add, map_mul, map_one, ev_rI, evs]
            by_cases hQP : Q = P
            · subst hQP
              rw [if_pos hP]
              ring
            · rw [hzQ Q hQP]
              split_ifs <;> ring
        have hsz : sgn z = -1 := by
          show η (GlobalTheory.InertTrivial.proj (1 - rI F E - s) hg z) = -1
          rw [hpz, hηz]
        obtain ⟨-, hgn⟩ := hlam
        have hmax : P.asIdeal.IsMaximal := P.isPrime.isMaximal P.ne_bot
        have hfinq : Finite (𝓞 E ⧸ P.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ P.ne_bot
        have hcard : Ideal.absNorm P.asIdeal = Nat.card (𝓞 E ⧸ P.asIdeal) := by
          rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
        have hl := ((hgn P.asIdeal hmax hfinq).2 hP).1
        rw [hcard, hl, MonoidHom.mul_apply, hκz, hsz, one_mul]
        simp
      · obtain ⟨z, hzP, hzQ⟩ := exists_local (F := F) P
        refine ⟨z, hzP, hzQ, ?_⟩
        rw [hκ.gen P hP z hzP hzQ, MonoidHom.mul_apply,
          hsgn1 z (fun Q hQ => hzQ Q (fun h => hP (h ▸ hQ))), mul_one]
  obtain ⟨a, b, hb0, hab⟩ := IsFractionRing.div_surjective (𝓞 E) x
  have hbE : algebraMap (𝓞 E) E b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb0
  have haE : algebraMap (𝓞 E) E a ≠ 0 := by
    intro h
    apply hx
    rw [← hab, h, zero_div]
  have hb0' : b ≠ 0 := fun h => hbE (by rw [h, map_zero])
  have haxb : algebraMap (𝓞 E) E a = algebraMap (𝓞 E) E b * x := by
    rw [← hab]
    field_simp
  set xu : Eˣ := Units.mk0 x hx with hxu
  set au : Eˣ := Units.mk0 _ haE with hau_def
  set bu : Eˣ := Units.mk0 _ hbE with hbu_def
  have hau : au = bu * xu := Units.ext (by simp [au, bu, xu, haxb])
  have hpa := hpsi a au rfl
  have hpb := hpsi b bu rfl
  have hNb0 : Ideal.absNorm (Ideal.span {b}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hb0'
  have hN : Ideal.absNorm (Ideal.span {a}) = Ideal.absNorm (Ideal.span {b}) * k := by
    have hq : ((Ideal.absNorm (Ideal.span {a}) : ℕ) : ℚ) =
        (Ideal.absNorm (Ideal.span {b}) : ℚ) * (k : ℚ) := by
      rw [Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton, hk, Nat.cast_natAbs, Nat.cast_natAbs]
      push_cast
      rw [Algebra.coe_norm_int, Algebra.coe_norm_int, ← abs_mul, ← map_mul]
      congr 2
    exact_mod_cast hq
  have hlamk : lam k = ((κ * sgn) (Units.map ↑(incAF F E) xu) : ℂ) * (Real.sqrt k : ℂ) := by
    have hl0 : lam (Ideal.absNorm (Ideal.span {b})) ≠ 0 := hlam.1 _ hNb0
    rw [hN, hau] at hpa
    simp only [map_mul, Circle.coe_mul, Nat.cast_mul] at hpa
    rw [Real.sqrt_mul (Nat.cast_nonneg _), hpb] at hpa
    push_cast at hpa
    apply mul_left_cancel₀ hl0
    rw [hpb]
    linear_combination hpa
  set xA : (AEF F E)ˣ := Units.map ↑(incAF F E) xu with hxA
  have hyA : y = GlobalTheory.InertTrivial.proj s hss xA := by
    apply Units.ext
    rw [hy, GlobalTheory.InertTrivial.proj_val]
    rfl
  have h3d := GlobalTheory.EtaProduct.proj_three hrr hss hrs hg xA
  have hηx : η xA = 1 := h1.2 xu
  have hη3 : η y * sgn xA * η (GlobalTheory.InertTrivial.proj (rI F E) hrr xA) = 1 := by
    rw [hyA]
    show η (GlobalTheory.InertTrivial.proj s hss xA) * η (GlobalTheory.InertTrivial.proj (1 - rI F E - s) hg xA) *
      η (GlobalTheory.InertTrivial.proj (rI F E) hrr xA) = 1
    rw [← map_mul, ← map_mul, ← h3d, hηx]
  have hκg : κ (GlobalTheory.InertTrivial.proj (1 - rI F E - s) hg xA) = 1 := by
    apply hκ.ker
    intro Q hQ
    rw [wv_apply, hev_proj, evg, if_neg hQ]
    simp
  have hκr : κ (GlobalTheory.InertTrivial.proj (rI F E) hrr xA) = 1 := by
    apply hκ.ker
    intro Q _
    rw [wv_apply, hev_proj, ev_rI]
    simp
  have hκy : κ y = κ xA := by
    rw [hyA]
    conv_rhs => rw [h3d]
    rw [map_mul, map_mul, hκg, hκr, mul_one, mul_one]
  have hreal := eta_real h3 xA
  have hτ : ∀ w, (piInf (B.emb w)) (↑xA : AEF F E) = tauB B w x := fun w => piInf_inc (B.emb w) x
  simp only [hτ] at hreal
  have hτ0 : ∀ w, tauB B w x ≠ 0 := fun w => (map_ne_zero _).mpr hx
  have hn0 : ∀ w, (‖tauB B w x‖ : ℂ) ≠ 0 := fun w => by
    exact_mod_cast (norm_ne_zero_iff.mpr (hτ0 w))
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      rw [h0, Nat.cast_zero, eq_comm, abs_eq_zero] at hk
      exact (Algebra.norm_ne_zero_iff.mpr hx) hk
    · exact h0
  refine ⟨Real.sqrt k * ∏ w, ‖tauB B w x‖, ?_, ?_⟩
  · apply mul_pos
    · exact Real.sqrt_pos.mpr (by exact_mod_cast hkpos)
    · exact Finset.prod_pos (fun w _ => norm_pos_iff.mpr (hτ0 w))
  · have hT : ∏ w, tauB B w x = (∏ w, (tauB B w x / (‖tauB B w x‖ : ℂ))) * ∏ w, (‖tauB B w x‖ : ℂ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun w _ => ?_)
      rw [div_mul_cancel₀ _ (hn0 w)]
    have hX : (η y : ℂ) * (sgn xA : ℂ) * (∏ w, (tauB B w x / (‖tauB B w x‖ : ℂ))) = 1 := by
      rw [← hreal, ← Circle.coe_mul, ← Circle.coe_mul, hη3, Circle.coe_one]
    have hY : (κ y : ℂ) * (κ y : ℂ) = 1 := by
      rw [← Circle.coe_mul, hκ.sq y, Circle.coe_one]
    rw [MonoidHom.mul_apply, Circle.coe_mul, hlamk, MonoidHom.mul_apply, Circle.coe_mul, ← hκy, hT]
    push_cast
    linear_combination ((Real.sqrt k : ℂ) * (∏ w, (‖tauB B w x‖ : ℂ)) * ((κ y : ℂ) * (κ y : ℂ))) * hX +
      ((Real.sqrt k : ℂ) * (∏ w, (‖tauB B w x‖ : ℂ))) * hY
end Main
end UpperTheory.TP.W
end
end

set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
open Formalism.IndefR.LiftF Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory.ThKW PositivityTheory.ThKW.AutEtaA
open UpperTheory.TP.W
namespace UpperTheory.TP.W
theorem _root_.solution :
    EtaProdK := by
  intro F E _ _ _ _ _ σ B hcm hun η h1 h2 h3 h4 lam hlam κ hκ
  exact eta_prod_all hcm hun h1 h2 h3 h4 hlam hκ
end UpperTheory.TP.W

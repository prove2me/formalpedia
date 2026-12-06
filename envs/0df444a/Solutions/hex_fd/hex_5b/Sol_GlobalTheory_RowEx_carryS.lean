-- Prove2me | solution 1 for GlobalTheory.RowEx.carryS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:45:47.827765+00:00
-- url     : https://prove2.me/submissions/c4f11564-c284-4e58-bc7e-44cc0af7bfda

import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_61.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CarrySecond
import Theorems.hex_5b.hex_90.Thm_GlobalTheory_RowEx_CarryTr_lat_eq_of_sd
import Theorems.hex_46.hex_be.Thm_GlobalTheory_RowEx_CarryTr_trGL_heq
import Theorems.hex_b3.hex_36.Thm_GlobalTheory_RowEx_CarryTr_isFrame_tr
import Theorems.hex_9d.hex_66.Thm_GlobalTheory_RowEx_CarryTr_uLat_tr
import Theorems.hex_b3.hex_56.Thm_GlobalTheory_RowEx_CarryTr_trU_heq
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_RowEx_CarryTr_frOn_tr
import Theorems.hex_71.hex_2f.Thm_GlobalTheory_RowEx_CarryTr_uSupp_tr
import Theorems.hex_ed.hex_d4.Thm_GlobalTheory_RowEx_CarryTr_top_tr
import Theorems.hex_1f.hex_8e.Thm_GlobalTheory_RowEx_CarryTr_sumFrame_tr
import Theorems.hex_95.hex_ba.Thm_P2M_GlobalTheory_RowEx_CarryTr_isFrame_tr__007433a1b7e5
import Theorems.hex_47.hex_35.Thm_GlobalTheory_RowEx_CarryTr_val_heq
import Theorems.hex_d3.hex_60.Thm_GlobalTheory_RowEx_CarryTr_trFun_heq
import Theorems.hex_bf.hex_81.Thm_GlobalTheory_RowEx_CarryTr_neg_heq
import Theorems.hex_eb.hex_27.Thm_GlobalTheory_RowEx_CarryTr_colLat_heq
import Theorems.hex_4b.hex_0f.Thm_GlobalTheory_RowEx_CarryTr_frC_heq
import Theorems.hex_a8.hex_e2.Thm_GlobalTheory_RowEx_CarryTr_oddGenerator_condition_of_rank_eq_heq
import Theorems.hex_34.hex_f8.Thm_GlobalTheory_RowEx_CarryTr_vac_tr
import Theorems.hex_81.hex_a3.Thm_GlobalTheory_RowEx_CarryTr_fockVectorNormalisation_of_space_eq_heq
import Theorems.hex_2f.hex_76.Thm_GlobalTheory_RowEx_CarryTr_rk_eq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_0f.hex_5e.Thm_GlobalTheory_ChiGrid_colY_m
import Theorems.hex_a6.hex_6a.Thm_GlobalTheory_ChrEqUnique_idc_unique
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_23.hex_7a.Thm_GlobalTheory_Grid_rk_eq
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_57.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ToricSymbols_coe_conjChar
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_ca.hex_4d.Thm_GlobalTheory_OddRank_row
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_48.hex_dd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_last
import Theorems.hex_38.hex_bd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_mid
import Theorems.hex_d6.hex_2e.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_zero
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.AutMult.toFin_coe
attribute [local simp] GlobalTheory.AutMult.toFin_coe_inf
attribute [local simp] GlobalTheory.AutMult.toInf_coe
attribute [local simp] GlobalTheory.AutMult.toInf_coe_fin
attribute [local simp] GlobalTheory.AutMult.toRep_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.GLDuality.pieceRep_tmul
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
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resL_lagr
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resR_lagr
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols.coe_conjChar
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.KFinVec.mem_kFinSub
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
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
attribute [local simp] GlobalTheory.PeirceDecompositionCut.peirceProjection_apply
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnitaryTheta.formV_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_last
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_mid
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
noncomputable section
open GlobalTheory GlobalTheory.RowEx
open GlobalTheory.Mem GlobalTheory.RowEx.CarryTr
set_option maxHeartbeats 4000000
namespace GlobalTheory.RowEx
theorem _root_.solution : CarryS := by
  intro X X' T T' L L' μ₀ μ₀' ι hL sc G G' hG W W' hW S
  obtain ⟨m, hm⟩ : ∃ m, X.toD7.R.m = m := ⟨_, rfl⟩
  have h2m : 2 ≤ m := hm ▸ X.toD7.R.two_le_m
  obtain ⟨m', hm'⟩ : ∃ m', X'.toD7.R.m = m' := ⟨_, rfl⟩
  obtain ⟨B, C, Wr, V, Ss, N, Gj⟩ := X
  obtain ⟨B', C', Wr', V', Ss', N', Gj'⟩ := X'
  have h := hL.pre
  cases B
  cases B'
  dsimp only at h
  subst h
  have em : m = m' := hm.symm.trans hm'
  subst em
  have eQ : ∀ t, L'.Q t = L.Q (ι t) := fun t => eq_of_heq (hL.Q t)
  obtain ⟨f, f', hf, hC, hC'⟩ := hL.C
  have hf' : f' = f := eq_of_heq hf
  subst hf'
  have eMu0 : ∀ j, 1 ≤ j → j ≤ m → L'.mu0 j = L.mu0 j := by
    intro j h1 h2
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < _ := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (h2.trans_eq hm.symm)
    have a := hL.is'.mu0 ⟨k, hk⟩
    have b := hL.is.mu0 ⟨k, hk⟩
    rw [hC'] at a
    rw [hC] at b
    exact GlobalTheory.ChrEqUnique.idc_unique _ _ _ _ a b
  have eXi : ∀ t, L'.xi t = L.xi (ι t) := fun t => by
    have a := hL.is'.xi t
    rw [eq_of_heq (hL.xi t)] at a
    exact GlobalTheory.ChrEqUnique.idc_unique _ _ _ _ a (hL.is.xi (ι t))
  have eMu : ∀ t j, 1 ≤ j → j ≤ m → L'.mu t j = L.mu (ι t) j := fun t j h1 h2 => by
    show L'.mu0 j * L'.xi t = L.mu0 j * L.xi (ι t)
    rw [eMu0 j h1 h2, eXi]; try rfl
  have ev0 : G'.pl.v0 = G.pl.v0 := eq_of_heq hG.v0
  have ew : G'.pl.w = G.pl.w := eq_of_heq hG.w
  have eS0 : G'.pl.S0 = G.pl.S0 := by unfold ChiGrid.Places.S0; rw [ev0]; rfl
  have eW0 : G'.pl.W0 = G.pl.W0 := by unfold ChiGrid.Places.W0; rw [eS0, ew]; try rfl
  have ecos : ∀ w, cosExp G' w = cosExp G w := fun w => by
    unfold cosExp ChiGrid.Places.depth; rw [eW0, ev0]; rfl
  have eloc : ∀ t, locPl G' t = locPl G (ι t) := fun t => by unfold locPl; rw [eW0, eQ]; try rfl

  have eΛX : L'.ΛX = L.ΛX := lat_eq_of_sd hL.is'.βX hL.is.βX
  have eV0 : G'.V (.grid 0 m) = G.V (.grid 0 m) :=
    hm ▸ (congrArg LSp.sp (colY_m L')).trans (congrArg LSp.sp (colY_m L)).symm
  have eΛ0 : HEq (G'.Λ (.grid 0 m)) (G.Λ (.grid 0 m)) :=
    hm ▸ ((congr_arg_heq LSp.lat (colY_m L')).trans (heq_of_eq eΛX)).trans (congr_arg_heq LSp.lat (colY_m L)).symm
  have eVd : ∀ Y, DefNode m Y → G'.V Y = G.V Y ∧ HEq (G'.Λ Y) (G.Λ Y) := by
    rintro (⟨_ | i, j⟩ | i | j) hY
    · obtain ⟨-, rfl⟩ := hY; exact ⟨eV0, eΛ0⟩
    · exact ⟨eq_of_heq (hG.grid i j).1, (hG.grid i j).2⟩
    · exact absurd hY id
    · exact ⟨eq_of_heq (hG.top j).1, (hG.top j).2⟩

  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩

  classical
  have eVs : ∀ i j, i ≠ 0 → (G'.sp.Vs i j).sp = (G.sp.Vs i j).sp := fun i j h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h; exact eq_of_heq (hG.grid k j).1
  have eΛs : ∀ i j, i ≠ 0 → HEq (G'.sp.Vs i j).lat (G.sp.Vs i j).lat := fun i j h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h; exact (hG.grid k j).2
  obtain ⟨B', hB'⟩ : ∃ B' : Frames G', ∀ i j, i ≠ 0 → HEq (B'.β i j) (S.B.β i j) := by
    refine ⟨⟨fun i j => if h : i = 0 then 1 else trGL (eVs i j h) (S.B.βs i j), fun i j h1 h2 h3 => ?_⟩, fun i j h => ?_⟩
    · have h0 : i ≠ 0 := by omega
      simp only [dif_neg h0]
      exact isFrame_tr _ (eΛs i j h0) (S.B.isFrame i j h1 (h2.trans_eq (hm.trans hm.symm)) (h3.trans_eq (hm.trans hm.symm)))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      dsimp only [Frames.β]
      rw [dif_neg h]
      exact trGL_heq _ _
  have eVt : ∀ j, G'.V (.top j) = G.V (.top j) := fun j => eq_of_heq (hG.top j).1

  have eVd' : ∀ Y, DefNode m Y → G'.V Y = G.V Y := fun Y h => (eVd Y h).1
  obtain ⟨fr', hfr⟩ : ∃ fr' : ∀ Y : Node, GL (Fin (G'.V Y).rank) _, ∀ Y, DefNode m Y → HEq (fr' Y) (S.N.fr Y) :=
    ⟨fun Y => if h : DefNode m Y then trGL (eVd' Y h) (S.N.fr Y) else 1, fun Y h => by
      simp only [dif_pos h]; exact trGL_heq _ _⟩
  obtain ⟨u', hu'⟩ : ∃ u' : ∀ Y : Node, GfC (D := dOf L) (G'.V Y), ∀ Y, DefNode m Y → HEq (u' Y) (S.N.u Y) :=
    ⟨fun Y => if h : DefNode m Y then trU (eVd' Y h) (S.N.u Y) else 1, fun Y h => by
      simp only [dif_pos h]; exact trU_heq _ _⟩

  have hTd : DefNode m (.top _) := hm'.le
  have hGd : DefNode m (.grid _ _) := (⟨hm'.le, hm'⟩ : _ ≤ m ∧ _ = m)
  have hTop := top_tr (D := dOf L) (eVd' _ hGd) (eVd' _ hTd) hG.topDec.1 hG.topDec.2 G.sp.topDec.rank G'.sp.topDec.rank
    (hfr _ hGd) (hfr _ hTd) (hu' _ hGd) (hu' _ hTd) S.N.fr_top S.N.fr_last S.N.u_top S.N.u_last
  obtain ⟨N', hNS, hN'⟩ : ∃ N' : Std G' Set.univ, N'.S = S.N.S ∧
      ∀ Y, DefNode m Y → HEq (N'.fr Y) (S.N.fr Y) ∧ HEq (N'.u Y) (S.N.u Y) := by
    refine ⟨{ S := S.N.S, prime := S.N.prime, off := ?_, unr := ?_, fr := fr', fr_on := ?_, u := ((by with_unfolding_all exact (u' :))), u_supp := ?_,
              u_lat := ?_, fr_top := ((by with_unfolding_all exact (hTop.1 :))), fr_last := ((by with_unfolding_all exact (hTop.2.1 :))),
              u_top := ((by with_unfolding_all exact (hTop.2.2.1 :))), u_last := ((by with_unfolding_all exact (hTop.2.2.2 :))) }, rfl,
      fun Y h => ⟨hfr Y h, (by with_unfolding_all exact (hu' Y h :))⟩⟩
    · intro w hw
      obtain ⟨a, b, c⟩ := S.N.off w hw
      exact ⟨by rw [eS0]; exact a, fun t _ w' hw' => b (ι t) trivial w' (by rw [← eQ]; exact hw'), c⟩
    · intro w hw e he t _ j h1 h2
      rw [eMu t j h1 (h2.trans_eq hm')]
      exact S.N.unr w hw e he (ι t) trivial j h1 (h2.trans_eq (hm'.trans hm.symm))
    · intro Y hY
      have h : DefNode m Y := hm' ▸ hY
      exact (by with_unfolding_all exact (frOn_tr (D := dOf L) (eVd' Y h) (hfr Y h) (S.N.fr_on Y (hm.symm ▸ h)) :))
    · intro Y hY
      have h : DefNode m Y := hm' ▸ hY
      exact (by with_unfolding_all exact (uSupp_tr (D := dOf L) (eVd' Y h) (hu' Y h) (S.N.u_supp Y (hm.symm ▸ h)) :))
    · intro Y hY
      have h : DefNode m Y := hm' ▸ hY
      exact (by with_unfolding_all exact (uLat_tr (D := dOf L) (eVd' Y h) (eVd Y h).2 (hfr Y h) (hu' Y h) (S.N.u_lat Y (hm.symm ▸ h)) :))

  obtain ⟨βp', hβp'⟩ : ∃ βp' : ∀ j, GL (Fin (G'.V (.top j)).rank) (Formalism.IndefR.Lev.EAf (dOf L)), ∀ j, HEq (βp' j) (S.βp j) :=
    ⟨fun j => trGL (eVt j) (S.βp j), fun j => trGL_heq _ _⟩
  have hm0 : ∀ {n : ℕ}, n = m → n ≠ 0 := fun h => by omega
  have eVm : ∀ j, G'.V (.grid _ j) = G.V (.grid _ j) := fun j => by
    have := (hG.grid k j).1
    rw [← hk, ← hm'] at this
    exact eq_of_heq this

  have eψ : W'.ψ = W.ψ := eq_of_heq hW.ψ
  have eθ : W'.θ = W.θ := eq_of_heq hW.θ
  have eP : ∀ p, DefPair m p → G'.pS p = G.pS (mapPair ι p) ∧ G'.pT p = G.pT (mapPair ι p) := by
    rintro (⟨i, j⟩ | ⟨t, i, j⟩ | i | ⟨t, j⟩) hp
    · exact ⟨congrArg negSp (eVd' (.grid (i + 1) j) ⟨hp.1, hp.2⟩), eVd' (.grid i j) ⟨by have := hp.1; omega, hp.2⟩⟩
    · exact absurd hp id
    · exact absurd hp id
    · exact ⟨eVt j, eVt (j + 1)⟩
  have hmap : ∀ p, DefPair m p → DefPair m (mapPair ι p) := by
    rintro (⟨i, j⟩ | ⟨t, i, j⟩ | i | ⟨t, j⟩) hp <;> exact hp
  obtain ⟨e0', he0', ze0'⟩ : ∃ e0' : ∀ p : Pair T', Formalism.MainNotions.TaylorLogMetric.VC (dOf L) (G'.pS p).rank (G'.pT p).rank → ℂ,
      (∀ p, DefPair m p → HEq (e0' p) (S.Z.e0 (mapPair ι p))) ∧ ∀ p, ¬ DefPair m p → e0' p = 0 := by
    refine ⟨fun p => if h : DefPair m p then trFun (F := fun nk : ℕ × ℕ => Formalism.MainNotions.TaylorLogMetric.VC (dOf L) nk.1 nk.2 → ℂ)
      (Prod.ext (rk_eq (eP p h).1) (rk_eq (eP p h).2) : ((G'.pS p).rank, (G'.pT p).rank) =
        ((G.pS (mapPair ι p)).rank, (G.pT (mapPair ι p)).rank)) (S.Z.e0 (mapPair ι p)) else 0,
      fun p h => ?_, fun p h => ?_⟩
    · simp only [dif_pos h]; exact trFun_heq _ _
    · simp only [dif_neg h]
  obtain ⟨vac', hvac', zvac'⟩ : ∃ vac' : ∀ p : Pair T', Formalism.IndefR.Datum.WO (D := dOf L) (G'.pS p) (G'.pT p) → ℂ,
      (∀ p, DefPair m p → HEq (vac' p) (S.Z.vac (mapPair ι p))) ∧ ∀ p, ¬ DefPair m p → vac' p = 0 := by
    refine ⟨fun p => if h : DefPair m p then trFun (F := fun ST : HSp (dOf L) × HSp (dOf L) => Formalism.IndefR.Datum.WO ST.1 ST.2 → ℂ)
      (Prod.ext (eP p h).1 (eP p h).2 : (G'.pS p, G'.pT p) = (G.pS (mapPair ι p), G.pT (mapPair ι p))) (S.Z.vac (mapPair ι p))
      else 0, fun p h => ?_, fun p h => ?_⟩
    · simp only [dif_pos h]; exact trFun_heq _ _
    · simp only [dif_neg h]
  have hDN : ∀ Y, DefNode m Y → DefNode _ Y := fun Y h => hm'.symm ▸ h
  have vacDD : ∀ ψ θ (S T : HSp (dOf L)) cS cT LS LT f, Formalism.IndefR.Datum.IsVacO (D := dOf L) ψ θ S T cS cT LS LT f →
      Formalism.IndefR.Datum.IsVacO (D := dOf L') ψ θ S T cS cT LS LT f := by
    rintro ψ θ S T cS cT LS LT f ⟨h1, ⟨hinf, ⟨q, l, c, s⟩, hlat, hfock, hnorm⟩⟩
    exact ⟨(by with_unfolding_all exact (h1 :)), ⟨(by with_unfolding_all exact (hinf :)), ⟨(by with_unfolding_all exact (q :)), (by with_unfolding_all exact (l :)), (by with_unfolding_all exact (c :)), (by with_unfolding_all exact (s :))⟩, (by with_unfolding_all exact (hlat :)),
      (by with_unfolding_all exact (hfock :)), (by with_unfolding_all exact (hnorm :))⟩⟩
  obtain ⟨Z', hZδ, hZ'⟩ : ∃ Z' : Normal W' N', Z'.δ = S.Z.δ ∧
      ∀ p, DefPair m p → HEq (Z'.vac p) (S.Z.vac (mapPair ι p)) ∧ Z'.c0 p = S.Z.c0 (mapPair ι p) := by
    refine ⟨{ δ := S.Z.δ, crv := ((by with_unfolding_all exact (S.Z.crv :))), t0 := S.Z.t0, pt0 := ((by with_unfolding_all exact (S.Z.pt0 :))), e0 := ((by with_unfolding_all exact (e0' :))),
              e0_is := ?_, vac := ((by with_unfolding_all exact (vac' :))), vac_is := ?_, c0 := fun p => S.Z.c0 (mapPair ι p), kernelNorm_constant_spec := ?_,
              free := ?_ }, rfl, fun p h => ⟨(by with_unfolding_all exact (hvac' p h :)), rfl⟩⟩
    · intro p hp
      have h : DefPair m p := hm' ▸ hp
      exact (by with_unfolding_all exact (oddGenerator_condition_of_rank_eq_heq (D := dOf L) (rk_eq (eP p h).1) (rk_eq (eP p h).2) (he0' p h)
        (S.Z.e0_is (mapPair ι p) (hm.symm ▸ hmap p h)) :))
    · intro p hp
      have h : DefPair m p := hm' ▸ hp
      rcases p with ⟨i, j⟩ | ⟨t, i, j⟩ | i | ⟨t, j⟩
      · have hS := eVd' (.grid (i + 1) j) ⟨h.1, h.2⟩
        have hT := eVd' (.grid i j) ⟨by have := h.1; omega, h.2⟩
        exact (by with_unfolding_all exact (vacDD _ _ _ _ _ _ _ _ _ <| vac_tr (D := dOf L) eψ eθ (congrArg negSp hS) hT (neg_heq hS (hW.cart _ (hDN (.grid (i + 1) j) ⟨h.1, h.2⟩)))
          (hW.cart _ (hDN (.grid i j) ⟨by have := h.1; omega, h.2⟩)) (colLat_heq hS (hN' (.grid (i + 1) j) ⟨h.1, h.2⟩).1)
          (colLat_heq hT (hN' (.grid i j) ⟨by have := h.1; omega, h.2⟩).1) (hvac' _ h) (S.Z.vac_is (.chi i j) (hm.symm ▸ h)) :))
      · exact absurd h id
      · exact absurd h id
      · have hS := eVt j
        have hT := eVt (j + 1)
        exact (by with_unfolding_all exact (vacDD _ _ _ _ _ _ _ _ _ <| vac_tr (D := dOf L) eψ eθ hS hT (hW.cart _ (hDN (.top j) (by have h' : j + 1 ≤ m := h; show j ≤ m; omega)))
          (hW.cart _ (hDN (.top (j + 1)) h)) (colLat_heq hS (hN' (.top j) (by have h' : j + 1 ≤ m := h; show j ≤ m; omega)).1)
          (colLat_heq hT (hN' (.top (j + 1)) h).1) (hvac' _ h) (S.Z.vac_is (.top (ι t) j) (hm.symm ▸ h)) :))
    · intro p hp
      have h : DefPair m p := hm' ▸ hp
      rcases p with ⟨i, j⟩ | ⟨t, i, j⟩ | i | ⟨t, j⟩
      · have hS := eVd' (.grid (i + 1) j) ⟨h.1, h.2⟩
        have hT := eVd' (.grid i j) ⟨by have := h.1; omega, h.2⟩
        exact (by with_unfolding_all exact (fockVectorNormalisation_of_space_eq_heq (D := dOf L) eψ eθ (congrArg negSp hS) hT (neg_heq hS (hW.cart _ (hDN (.grid (i + 1) j) ⟨h.1, h.2⟩)))
          (hW.cart _ (hDN (.grid i j) ⟨by have := h.1; omega, h.2⟩)) (frC_heq hS (hN' (.grid (i + 1) j) ⟨h.1, h.2⟩).1)
          (frC_heq hT (hN' (.grid i j) ⟨by have := h.1; omega, h.2⟩).1) (hvac' _ h) (he0' _ h) _ _ _
          (S.Z.kernelNorm_constant_spec (.chi i j) (hm.symm ▸ h)) :))
      · exact absurd h id
      · exact absurd h id
      · have hS := eVt j
        have hT := eVt (j + 1)
        exact (by with_unfolding_all exact (fockVectorNormalisation_of_space_eq_heq (D := dOf L) eψ eθ hS hT (hW.cart _ (hDN (.top j) (by have h' : j + 1 ≤ m := h; show j ≤ m; omega)))
          (hW.cart _ (hDN (.top (j + 1)) h)) (frC_heq hS (hN' (.top j) (by have h' : j + 1 ≤ m := h; show j ≤ m; omega)).1)
          (frC_heq hT (hN' (.top (j + 1)) h).1) (hvac' _ h) (he0' _ h) _ _ _ (S.Z.kernelNorm_constant_spec (.top (ι t) j) (hm.symm ▸ h)) :))
    · intro t t' j
      by_cases hj : DefPair m (Pair.top t j : Pair T')
      · have hj' : DefPair m (Pair.top t' j : Pair T') := hj
        obtain ⟨f1, f2, f3⟩ := S.Z.free (ι t) (ι t') j
        refine ⟨?_, ?_, f3⟩
        · exact (by with_unfolding_all exact (eq_of_heq ((he0' _ hj).trans ((heq_of_eq f1).trans (he0' _ hj').symm)) :))
        · exact (by with_unfolding_all exact (eq_of_heq ((hvac' _ hj).trans ((heq_of_eq f2).trans (hvac' _ hj').symm)) :))
      · have hj' : ¬ DefPair m (Pair.top t' j : Pair T') := hj
        obtain ⟨_, _, f3⟩ := S.Z.free (ι t) (ι t') j
        exact ⟨(by with_unfolding_all exact ((ze0' _ hj).trans (ze0' _ hj').symm :)), (by with_unfolding_all exact ((zvac' _ hj).trans (zvac' _ hj').symm :)), f3⟩
  refine ⟨{ B := B', βp := ((by with_unfolding_all exact (βp' :))), βp_is := ?_, row := ?_, last := ?_, N := N', Z := Z',
            PA := ((by with_unfolding_all exact (S.PA :))), PA_dvd := ((by with_unfolding_all exact (S.PA_dvd :))), PA_one := ((by with_unfolding_all exact (S.PA_one :))) }, ?_⟩
  · intro j hj
    exact (by with_unfolding_all exact (isFrame_tr' (D := dOf L) (eVt j) (hG.top j).2 (hβp' j) (S.βp_is j hj) :))
  · intro t _ w hw j hj
    have hw' : w ∈ locPl G (ι t) := by rw [← eloc]; exact hw
    have h := S.row (ι t) trivial w hw' j hj
    rw [ecos w]
    exact (by with_unfolding_all exact (sumFrame_tr (D := dOf L) (eVt j) (eVm j) (hG.rowDec j hj hj).1 (hG.rowDec j hj hj).2 (G.rowDec j hj).rank
      (G'.rowDec j hj).rank (hβp' j) (hB' _ j (hm0 hm')) h :))
  · intro t _ w hw
    have hw' : w ∈ locPl G (ι t) := by rw [← eloc]; exact hw
    have h := S.last (ι t) trivial w hw'
    exact (by with_unfolding_all exact (sumFrame_tr (D := dOf L) (eVd' _ hGd) (eVt _) hG.topDec.1 hG.topDec.2 G.sp.topDec.rank G'.sp.topDec.rank
      (hB' _ _ (hm0 hm')) (hβp' _) h :))
  · refine ⟨fun i j => hB' (i + 1) j (Nat.succ_ne_zero i), fun j => (by with_unfolding_all exact (hβp' j :)), fun Y hY => ?_, hZδ,
      fun p hp => hZ' p (hm' ▸ hp), (by with_unfolding_all exact ((HEq.refl S.PA) :))⟩
    have h : DefNode m Y := hm' ▸ hY
    exact ⟨(hN' Y h).1, (by with_unfolding_all exact (val_heq (D := dOf L) (eVd' Y h) (hN' Y h).2 :))⟩
end GlobalTheory.RowEx

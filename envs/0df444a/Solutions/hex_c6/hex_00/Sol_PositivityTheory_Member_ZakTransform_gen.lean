-- Prove2me | solution 1 for PositivityTheory.Member.ZakTransform.gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:21.544024+00:00
-- url     : https://prove2.me/submissions/76f652d6-7416-4801-99a4-8e23ace0cef3

import Mathlib
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftPRouteSmall
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_f8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaNormSqSumHeisenbergTranslatesDistinctChars
import Definitions.hex_82.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSeriesSummableOnCovolumeDomain
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ca.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplittingSplitOm
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilObjectsInhabited
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_95.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactOpenAddSubgroup
import Definitions.hex_f9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacterStatement
import Definitions.hex_8e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsThetaStatement
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRealPlaceSymplecticFormPositiveComplexStru
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_d5.hex_5b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_SiegelCompactSupport_ExistsRouteDatumTranslationCombinationGoodPlace
import Theorems.hex_31.hex_6f.Thm_PositivityTheory_Member_ZakTransform_svn
import Theorems.hex_41.hex_7d.Thm_PositivityTheory_Member_ZakTransform_comb
import Theorems.hex_b0.hex_66.Thm_PositivityTheory_Member_ZakTransform_schur
import Theorems.hex_4c.hex_12.Thm_PositivityTheory_Member_ZakTransform_stdF_mem
import Theorems.hex_29.hex_82.Thm_PositivityTheory_Member_ZakTransform_good_std
import Theorems.hex_e8.hex_9d.Thm_PositivityTheory_Member_ZakTransform_pure_mem
import Theorems.hex_ee.hex_b5.Thm_PositivityTheory_Member_ZakTransform_schA_le
import Theorems.hex_dd.hex_cd.Thm_PositivityTheory_Member_ZakTransform_off_at
import Theorems.hex_c4.hex_d3.Thm_PositivityTheory_Member_ZakTransform_lift_apply
import Theorems.hex_35.hex_ac.Thm_PositivityTheory_Member_ZakTransform_lift_tens
import Theorems.hex_60.hex_23.Thm_PositivityTheory_Member_ZakTransform_pure_update
import Theorems.hex_c0.hex_d8.Thm_PositivityTheory_Member_ZakTransform_indep_pure
import Theorems.hex_bf.hex_e3.Thm_PositivityTheory_Member_ZakTransform_lift_pure
import Theorems.hex_c1.hex_d6.Thm_PositivityTheory_Member_ZakTransform_lift_adm
import Theorems.hex_28.hex_e3.Thm_PositivityTheory_Member_ZakTransform_lift_lift
import Theorems.hex_40.hex_0c.Thm_PositivityTheory_Member_ZakTransform_lift_one
import Theorems.hex_47.hex_1e.Thm_PositivityTheory_Member_ZakTransform_schr_tens
import Theorems.hex_97.hex_8f.Thm_PositivityTheory_Member_ZakTransform_schr_zero
import Theorems.hex_85.hex_e0.Thm_PositivityTheory_Member_ZakTransform_lift_schr
import Theorems.hex_aa.hex_63.Thm_PositivityTheory_Member_ZakTransform_schr_mem_SB
import Theorems.hex_81.hex_ed.Thm_PositivityTheory_Member_ZakTransform_cont_at
import Theorems.hex_fb.hex_5f.Thm_PositivityTheory_Member_ZakTransform_pure_cont
import Theorems.hex_cd.hex_d3.Thm_PositivityTheory_Member_ZakTransform_pure_cs
import Theorems.hex_3e.hex_23.Thm_PositivityTheory_Member_ZakTransform_exists_bump
import Theorems.hex_7b.hex_de.Thm_PositivityTheory_Member_ZakTransform_rest_zero
import Theorems.hex_e6.hex_c0.Thm_PositivityTheory_Member_ZakTransform_tens_at
import Theorems.hex_cf.hex_12.Thm_PositivityTheory_Member_ZakTransform_sub_mem
import Theorems.hex_14.hex_db.Thm_PositivityTheory_Member_ZakTransform_int_sq
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_f9.hex_69.Thm_GlobalTheory_FockCompare_ThetaCont_continuous_conj
import Theorems.hex_e9.hex_b7.Thm_GlobalTheory_FockIndep_pure_mem
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_60.hex_05.Thm_GlobalTheory_Grow_IsQuotIntL1_mul_right
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_a1.hex_16.Thm_GlobalTheory_Grow_RapidDec_mul_right
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_c4.hex_09.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryConjugation_continuous_conj
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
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
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_df.hex_3e.Thm_GlobalTheory_OpTrace_IsTraceClass_comp_left
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_76.hex_12.Thm_GlobalTheory_SW_TensLat_pure_mem
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_39.hex_45.Thm_GlobalTheory_StepLaw_ResAt_mul
import Theorems.hex_50.hex_7d.Thm_GlobalTheory_StepLaw_UnrOff_mul
import Theorems.hex_ee.hex_c9.Thm_GlobalTheory_T_localComponents_nontrivial_adelic_character
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_fe.hex_8f.Thm_GlobalTheory_WeilM_schr_schr
import Theorems.hex_62.hex_ad.Thm_GlobalTheory_WeilM_thetaLin_apply
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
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
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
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
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.Doubling.flatSec_self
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



set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (pure tens SInf evI At Rest Acts piW)
open GlobalTheory.EmbChart (atPlace atPlace_mul_right evFin_atPlace)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open PositivityTheory PositivityTheory.Member PositivityTheory.Member.ZakTransform
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {v : HeightOneSpectrum (𝓞 F)}
set_option maxHeartbeats 1600000
namespace PositivityTheory.Member.ZakTransform
theorem _root_.solution [IsTotallyReal F] (ψ : AddChar (AF F) ℂ) (hψ : IsCharAF F ψ) (hstd : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsStd ψ) {n d : ℕ}
    (hnd : 2 * n < d + 2)
    (e : (Matrix (Fin n) (Fin d) (Fv F v) × Matrix (Fin n) (Fin d) (Fv F v)) ≃ₗ[Fv F v]
      (Fin n × Fin d → Fv F v) × (Fin n × Fin d → Fv F v))
    (he : ∀ w w', (e w).1 ⬝ᵥ (e w').2 - (e w').1 ⬝ᵥ (e w).2 = trace (w.1 * w'.2ᵀ) - trace (w'.1 * w.2ᵀ))
    (O : GL (Fin n) (Fv F v) → Module.End ℂ ((Fin n × Fin d → AF F) → ℂ))
    (hmul : ∀ γ γ', O (γ * γ') = O γ' * O γ) (hone : O 1 = 1)
    (pres : ∀ γ, ∀ Φ ∈ schA F (Fin n × Fin d), O γ Φ ∈ schA F (Fin n × Fin d))
    (adm : ∀ γ, ∀ l ∈ (adeleClass F).adm (Fin n × Fin d), l ∘ₗ O γ ∈ (adeleClass F).adm (Fin n × Fin d))
    (unit : ∀ μ : @Measure (Fin n × Fin d → AF F) (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ →
      ∀ γ, ∀ φ ∈ schA F (Fin n × Fin d), ∫⁻ x, ‖O γ φ x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂μ)
    (impl : ∀ γ w, ∃ w', (∀ Φ ∈ schA F (Fin n × Fin d), O γ (schr ψ w Φ) = schr ψ w' (O γ Φ)) ∧ offP v w' = offP v w ∧
      ∀ Y Z, evP v w = e (Y, Z) → evP v w' = e ((γ⁻¹).1 * Y, γ.1ᵀ * Z)) :
    ∃ I : ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] (Matrix (Fin n) (Fin d) (Fv F v) → ℂ),
      Set.BijOn I (SB (Fin n × Fin d → Fv F v) : Set _) (SB (Matrix (Fin n) (Fin d) (Fv F v)) : Set _) ∧
      (∀ φ ∈ SB _, ∀ Y₀ Y, I (schr (psv v ψ) (e (Y₀, 0)) φ) Y = I φ (Y + Y₀)) ∧
      (∀ φ ∈ SB _, ∀ Z Y, I (schr (psv v ψ) (e (0, Z)) φ) Y = psv v ψ (trace (Y * Zᵀ)) * I φ Y) ∧
      ∀ Φ ∈ schA F (Fin n × Fin d), ∃ z : GL (Fin n) (Fv F v) →₀ ℂ, (z.sum fun _ a => a) ≠ 0 ∧
        (z.sum fun γ a => a • O γ Φ) ∈ Submodule.span ℂ {Ψ | ∃ f φ, Good φ ∧
          (∀ Y : Matrix (Fin n) (Fin d) (Fv F v), Y.rank ≠ n → I (φ v) Y = 0) ∧ Ψ = pure f φ} := by
  classical
  have hc : Continuous (psv v ψ) := hψ.1.comp cont_at
  have h1 : psv v ψ ≠ 1 := fun h => by
    obtain ⟨y, hy⟩ := (GlobalTheory.T.localComponents_nontrivial_adelic_character F ψ hψ).1 v
    exact hy (DFunLike.congr_fun h y)
  obtain ⟨I, J, hI, hJ, htr, hmod⟩ := svn (psv v ψ) hc h1 e he
  have inj : ∀ φ ∈ SB _, ∀ φ' ∈ SB _, I φ = I φ' → φ = φ' := fun φ h φ' h' e => by
    rw [← (hI φ h).2, e, (hI φ' h').2]
  refine ⟨I, ⟨fun φ h => (hI φ h).1, inj, fun f hf => ⟨J f, (hJ f hf).1, (hJ f hf).2⟩⟩, htr, hmod, ?_⟩
  have hfull : ∀ φ ∈ SB _, ∀ Y₀ Z Y, I (schr (psv v ψ) (e (Y₀, Z)) φ) Y =
      psv v ψ (-(⅟2 * trace (Y₀ * Zᵀ))) * (psv v ψ (trace ((Y + Y₀) * Zᵀ)) * I φ (Y + Y₀)) := fun φ hφ Y₀ Z Y => by
    have := congrArg (fun f => I f Y) (schr_schr (psv v ψ) (e (Y₀, 0)) (e (0, Z)) φ)
    simp only [he, ← map_add, Prod.mk_add_mk, add_zero, zero_add, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.zero_mul,
      trace_zero, sub_zero] at this
    rw [htr _ (schr_mem_SB hc _ hφ), hmod _ hφ] at this
    rw [this, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul]
  let S : GL (Fin n) (Fv F v) → Module.End ℂ ((Fin n × Fin d → Fv F v) → ℂ) := fun γ => J ∘ₗ sub γ ∘ₗ I
  have hS : ∀ γ, ∀ φ ∈ SB _, S γ φ ∈ SB _ := fun γ φ h => (hJ _ (sub_mem γ (hI φ h).1)).1
  have IS : ∀ γ, ∀ φ ∈ SB _, ∀ Y, I (S γ φ) Y = I φ (γ.1 * Y) := fun γ φ h Y =>
    congrFun (hJ _ (sub_mem γ (hI φ h).1)).2 Y
  have SS : ∀ γ γ', ∀ φ ∈ SB _, S γ (S γ' φ) = S (γ' * γ) φ := fun γ γ' φ h =>
    inj _ (hS _ _ (hS _ _ h)) _ (hS _ _ h) (funext fun Y => by
      rw [IS _ _ (hS _ _ h), IS _ _ h, IS _ _ h, Units.val_mul, Matrix.mul_assoc])
  have S1 : ∀ φ ∈ SB _, S 1 φ = φ := fun φ h => inj _ (hS _ _ h) _ h (funext fun Y => by
    rw [IS _ _ h, Units.val_one, Matrix.one_mul])
  have Scomm : ∀ γ, ∀ φ ∈ SB _, ∀ Y₀ Z, S γ (schr (psv v ψ) (e (γ.1 * Y₀, (γ⁻¹).1ᵀ * Z)) φ) =
      schr (psv v ψ) (e (Y₀, Z)) (S γ φ) := fun γ φ h Y₀ Z =>
    inj _ (hS _ _ (schr_mem_SB hc _ h)) _ (schr_mem_SB hc _ (hS _ _ h)) (funext fun Y => by
      have t : ∀ A : Matrix (Fin n) (Fin d) (Fv F v), trace (γ.1 * A * ((γ⁻¹).1ᵀ * Z)ᵀ) = trace (A * Zᵀ) := fun A => by
        rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc,
          Units.inv_mul, Matrix.mul_one]
      rw [IS _ _ (schr_mem_SB hc _ h), hfull _ h, hfull _ (hS _ _ h), IS _ _ h, ← Matrix.mul_add, t, t])
  have key : ∀ γ, ∃ a : ℂ, ∀ Φ ∈ schA F (Fin n × Fin d), O γ Φ = a • lift v (S γ) Φ := fun γ => by
    obtain ⟨a, ha⟩ := schur F ψ hψ hstd (lift v (S γ⁻¹) * O γ) (fun l hl => adm γ _ (lift_adm (hS _) l hl))
      fun w Φ hΦ => by
        obtain ⟨w', h1, h2, h3⟩ := impl γ w
        obtain ⟨⟨Y, Z⟩, hYZ⟩ := e.surjective (evP v w)
        rw [Module.End.mul_apply, Module.End.mul_apply, h1 Φ hΦ]
        refine lift_schr ψ h2 (fun φ hφ => ?_) (pres γ Φ hΦ)
        rw [h3 Y Z hYZ.symm, ← hYZ, ← Scomm γ⁻¹ φ hφ, inv_inv]
    refine ⟨a, fun Φ hΦ => ?_⟩
    rw [← map_smul, ← ha Φ hΦ, Module.End.mul_apply,
      lift_lift (S'' := 1) (hS _) (fun φ h => by rw [SS _ _ _ h, inv_mul_cancel, S1 _ h]; rfl) (pres γ Φ hΦ), lift_one]
  choose χ₀ hχ using key
  obtain ⟨f₀, hf₀, hf0⟩ := exists_bump (F := F) (κ := Fin n × Fin d)
  let r := pure f₀ (Function.update (stdF (Fin n × Fin d)) v 1)
  have hr : Indep v r := indep_pure _ _
  let Ψ : (Matrix (Fin n) (Fin d) (Fv F v) → ℂ) → (Fin n × Fin d → AF F) → ℂ := fun f => tens (evFin F v) (J f) r
  have hΨ : ∀ f, Ψ f = pure f₀ (Function.update (stdF (Fin n × Fin d)) v (J f)) := fun f =>
    (pure_update f₀ good_std.2 _).symm
  have Ψm : ∀ f ∈ SB _, Ψ f ∈ schA F _ := fun f hf => hΨ f ▸ pure_mem _ (good_std.update (hJ f hf).1)
  have Ψc : ∀ f ∈ SB _, Continuous (Ψ f) := fun f hf => hΨ f ▸ pure_cont _ (good_std.update (hJ f hf).1)
  have Ψs : ∀ f ∈ SB _, HasCompactSupport (Ψ f) := fun f hf => hΨ f ▸ pure_cs _ hf₀ (good_std.update (hJ f hf).1)
  have Ψ0 : ∀ f ∈ SB _, Ψ f = 0 → f = 0 := fun f hf h => by
    have : J f = 0 := funext fun t => by
      have : tens (evFin F v) (J f) r (fun i => atPlace v (t i)) = 0 := congrFun h _
      rwa [tens_at hr, show r 0 = 1 from rest_zero hf0, mul_one] at this
    rw [← (hJ f hf).2, this, map_zero]
  have Ψa : ∀ f g, Ψ (f + g) = Ψ f + Ψ g := fun f g => funext fun x => by simp only [Ψ, tens, map_add, Pi.add_apply, add_mul]
  have Ψsm : ∀ (c : ℂ) f, Ψ (c • f) = c • Ψ f := fun c f => funext fun x => by
    simp only [Ψ, tens, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have ΨO : ∀ γ, ∀ f ∈ SB _, O γ (Ψ f) = χ₀ γ • Ψ (sub γ f) := fun γ f hf => by
    rw [hχ γ _ (Ψm f hf), lift_tens _ _ hr]
    show _ • tens _ (J (sub γ (I (J f)))) r = _
    rw [(hJ f hf).2]
  have hf₁ := (hI _ (stdF_mem (κ := Fin n × Fin d) v)).1
  have hne : ∀ γ, Ψ (sub γ (I (stdF _ v))) ≠ 0 := fun γ h => by
    have h2 := Ψ0 _ (sub_mem γ hf₁) h
    have h3 : I (stdF _ v) = 0 := funext fun Y => by
      have := congrFun h2 ((γ⁻¹).1 * Y)
      rwa [sub, LinearMap.funLeft_apply, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] at this
    have h4 := congrFun (inj _ (stdF_mem v) 0 (zero_mem _) (by rw [h3, map_zero])) 0
    rw [stdF, Set.indicator_of_mem (by exact fun i => zero_mem _)] at h4
    exact one_ne_zero h4
  let χ : GL (Fin n) (Fv F v) →* ℂ :=
    { toFun := χ₀
      map_one' := by
        have := ΨO 1 _ hf₁
        rw [hone, Module.End.one_apply] at this
        have e1 : sub 1 (I (stdF _ v)) = I (stdF _ v) := funext fun Y => congrArg (I (stdF _ v)) (Matrix.one_mul Y)
        refine smul_left_injective ℂ (hne 1) ?_
        simp only
        rw [← this, one_smul, e1]
      map_mul' := fun γ γ' => by
        have := ΨO (γ * γ') _ hf₁
        rw [hmul, Module.End.mul_apply, ΨO γ _ hf₁, map_smul, ΨO γ' _ (sub_mem γ hf₁), smul_smul] at this
        have e1 : sub γ' (sub γ (I (stdF _ v))) = sub (γ * γ') (I (stdF _ v)) :=
          funext fun Y => congrArg (I (stdF _ v)) (Matrix.mul_assoc _ _ Y).symm
        rw [e1] at this
        exact (smul_left_injective ℂ (hne _) this).symm }
  letI : MeasurableSpace (Fin n × Fin d → AF F) := borel _
  haveI : BorelSpace (Fin n × Fin d → AF F) := ⟨rfl⟩
  let μ : Measure (Fin n × Fin d → AF F) := Measure.addHaar
  have hint : ∀ f g : SB (Matrix (Fin n) (Fin d) (Fv F v)), Integrable (fun x => Ψ f x * (starRingEnd ℂ) (Ψ g x)) μ :=
    fun f g => ((Ψc _ f.2).mul (Complex.continuous_conj.comp (Ψc _ g.2))).integrable_of_hasCompactSupport
      (Ψs _ f.2).mul_right
  let B : SB (Matrix (Fin n) (Fin d) (Fv F v)) →ₗ[ℂ] SB (Matrix (Fin n) (Fin d) (Fv F v)) →ₗ⋆[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun f g => ∫ x, Ψ f x * (starRingEnd ℂ) (Ψ g x) ∂μ)
      (fun f f' g => by
        rw [← integral_add (hint _ _) (hint _ _)]
        simp only [Submodule.coe_add, Ψa, Pi.add_apply, add_mul])
      (fun c f g => by
        simp only [Submodule.coe_smul, Ψsm, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply, integral_const_mul])
      (fun f g g' => by
        rw [← integral_add (hint _ _) (hint _ _)]
        simp only [Submodule.coe_add, Ψa, Pi.add_apply, map_add, mul_add])
      (fun c f g => by
        simp only [Submodule.coe_smul, Ψsm, Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm _ ((starRingEnd ℂ) c),
          integral_const_mul])
  have Binv : ∀ (p : Matrix (Fin n) (Fin d) (Fv F v) × Matrix (Fin n) (Fin d) (Fv F v))
      (f f' g g' : SB (Matrix (Fin n) (Fin d) (Fv F v))), f'.1 = I (schr (psv v ψ) (e p) (J f)) →
      g'.1 = I (schr (psv v ψ) (e p) (J g)) → B f' g' = B f g := fun p f f' g g' hf hg => by
    let w : (Fin n × Fin d → AF F) × (Fin n × Fin d → AF F) := (fun i => atPlace v ((e p).1 i), fun i => atPlace v ((e p).2 i))
    have k : ∀ f f' : SB (Matrix (Fin n) (Fin d) (Fv F v)), f'.1 = I (schr (psv v ψ) (e p) (J f)) →
        Ψ f' = schr ψ w (Ψ f) := fun f f' hf => by
      rw [schr_tens ψ w _ hr, show offP v w = 0 from Prod.ext (funext fun i => off_at v _) (funext fun i => off_at v _),
        schr_zero, show evP v w = e p from Prod.ext (funext fun i => evFin_atPlace v _) (funext fun i => evFin_atPlace v _),
        hf]
      simp only [Ψ]
      rw [(hI _ (schr_mem_SB hc _ (hJ _ f.2).1)).2]
    show ∫ x, Ψ f' x * (starRingEnd ℂ) (Ψ g' x) ∂μ = ∫ x, Ψ f x * (starRingEnd ℂ) (Ψ g x) ∂μ
    rw [k f f' hf, k g g' hg, ← integral_add_right_eq_self (fun x => Ψ f x * (starRingEnd ℂ) (Ψ g x)) w.1]
    congr 1
    funext x
    simp only [schr, map_mul]
    rw [mul_mul_mul_comm, Complex.mul_conj', hψ.2.1]
    simp
  intro Φ hΦ
  obtain ⟨m, c, g, rfl⟩ := Submodule.mem_span_set'.1 (schA_le hΦ)
  choose f φ hφ hg using fun i => (g i).2
  obtain ⟨z, hz, hz'⟩ := comb (psv v ψ) hc h1 hnd χ B
    (fun Y₀ f f' g g' hf hg => Binv (Y₀, 0) f f' g g'
      (funext fun Y => by rw [htr _ (hJ _ f.2).1, (hJ _ f.2).2, hf])
      (funext fun Y => by rw [htr _ (hJ _ g.2).1, (hJ _ g.2).2, hg]))
    (fun Z f f' g g' hf hg => Binv (0, Z) f f' g g'
      (funext fun Y => by rw [hmod _ (hJ _ f.2).1, (hJ _ f.2).2, hf])
      (funext fun Y => by rw [hmod _ (hJ _ g.2).1, (hJ _ g.2).2, hg]))
    (fun x => hψ.2.1 _)
    (fun f hf h0 => by
      have h2 : ∫ x, Ψ f x * (starRingEnd ℂ) (Ψ f x) ∂μ = 0 := h0
      simp only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_eq_zero] at h2
      obtain ⟨x, hx⟩ := Function.ne_iff.1 fun h => hf (Subtype.ext (Ψ0 _ f.2 h))
      exact (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (f := fun x => ‖Ψ f x‖ ^ 2)
        ((Ψc _ f.2).norm.pow 2) ((Ψs _ f.2).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)) (fun x => by positivity)
        (x := x) (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))).ne' h2)
    (fun γ f f' hf => by
      have e1 : Ψ f' = O γ (Ψ f) := by
        rw [ΨO γ _ f.2, ← Ψsm]
        exact congrArg Ψ (funext hf)
      show ∫ x, Ψ f' x * (starRingEnd ℂ) (Ψ f' x) ∂μ = ∫ x, Ψ f x * (starRingEnd ℂ) (Ψ f x) ∂μ
      rw [int_sq μ ((Ψc _ f'.2).stronglyMeasurable_of_hasCompactSupport (Ψs _ f'.2)).aestronglyMeasurable,
        int_sq μ ((Ψc _ f.2).stronglyMeasurable_of_hasCompactSupport (Ψs _ f.2)).aestronglyMeasurable, e1,
        unit μ inferInstance γ _ (Ψm _ f.2)])
    (Finset.univ.image fun i => I (φ i v)) (fun f hf => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hf
      exact (hI _ ((hφ i).1 v)).1)
  refine ⟨z, hz, ?_⟩
  let Sz : Module.End ℂ ((Fin n × Fin d → Fv F v) → ℂ) := z.sum fun γ a => (a * χ₀ γ) • S γ
  have e1 : (z.sum fun γ a => a • O γ (∑ i, c i • (g i).1)) = lift v Sz (∑ i, c i • (g i).1) := by
    generalize (∑ i, c i • (g i).1) = Φ at hΦ
    funext x
    simp only [Finsupp.sum, hχ _ _ hΦ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lift_apply]
    simp only [Sz, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_assoc]
  rw [e1, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul, hg, lift_pure _ _ (hφ i)]
  have hv := (hφ i).1 v
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, (hφ i).update ?_, fun Y hY => ?_, rfl⟩)
  · simp only [Sz, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun γ _ => Submodule.smul_mem _ _ (hS _ _ hv)
  · rw [Function.update_self, ← hz' _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) Y hY]
    simp only [Sz, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, IS _ _ hv, mul_assoc]
    rfl
end PositivityTheory.Member.ZakTransform

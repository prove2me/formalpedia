-- Prove2me | solution 1 for PositivityTheory.Sph.Tr.closeSph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T17:38:29.342905+00:00
-- url     : https://prove2.me/submissions/3d8ff67b-eb39-4060-9e4e-9d44ab56002e

import Definitions.hex_03.hex_5f.Def_Development_WeilBound_ThetaLifts_AgreeOfLeaves
import Definitions.hex_b9.hex_bb.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaEvaluationZeroCone
import Definitions.hex_4e.hex_9f.Def_Development_WeilBound_ThetaLifts_WeilDomination_ExistsUnitChrWNe
import Definitions.hex_62.hex_2e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_InjPure
import Mathlib
import Definitions.hex_bb.hex_2b.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCountFinal
import Definitions.hex_19.hex_68.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtInt
import Definitions.hex_48.hex_47.Def_Development_WeilBound_ThetaLifts_WeilDomination_SwAnisoXOf
import Definitions.hex_6c.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BadFin
import Definitions.hex_2e.hex_62.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoCoinvariantsOfBernstein
import Definitions.hex_f0.hex_b4.Def_Development_WeilBound_ThetaLifts_SmallCones_SplitInv
import Definitions.hex_11.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_HypOf
import Definitions.hex_56.hex_7a.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_FLocBOf
import Definitions.hex_b9.hex_f7.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_BumpAFin
import Definitions.hex_b6.hex_47.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_DarbouxExt
import Definitions.hex_b3.hex_c4.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_UnramifiedDeterminedBySphericalHolds
import Definitions.hex_a9.hex_6b.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_RamifiedMultiplicityOneOfBernstein
import Definitions.hex_82.hex_e9.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ArchimedeanMultiplicityOneOfLie
import Definitions.hex_89.hex_a4.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_ExistsVol
import Definitions.hex_a2.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_LocAOf
import Definitions.hex_87.hex_d6.Def_Development_WeilBound_ThetaLifts_LocalTheory_LocBOf
import Definitions.hex_09.hex_80.Def_Development_WeilBound_ThetaLifts_Reductions_TopPolarZero_PolZero
import Definitions.hex_38.hex_5e.Def_Development_WeilBound_ThetaLifts_Reductions_JoinTriOf
import Definitions.hex_4e.hex_7d.Def_Development_WeilBound_ThetaLifts_SphericalLattices_SphericalClosure_EndCore
import Definitions.hex_ea.hex_be.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ThetaKillsCuspFormsSpherical
import Definitions.hex_11.hex_d9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HoweMaximalTori_MaxFinTOfPublished
import Definitions.hex_3c.hex_93.Def_Development_WeilBound_ThetaLifts_SphericalLattices_SphericalClosure_CloseSph
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_d7.hex_70.Thm_Formalism_G0_LengthLayersP_main
import Theorems.hex_93.hex_1f.Thm_Formalism_G0_TopsWeightFunctionBounds_main
import Theorems.hex_81.hex_d6.Thm_Formalism_G0_WalkSharpP_main
import Theorems.hex_1e.hex_96.Thm_Formalism_HermitianLatticesTheory_thetaBasic
import Theorems.hex_a5.hex_03.Thm_GlobalTheory_AbelianSumIdentityFirst_main
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CardQuotientPow_main
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_fc.hex_01.Thm_GlobalTheory_CompanionTheory_CoinvExact_main
import Theorems.hex_be.hex_4c.Thm_GlobalTheory_CompanionTheory_QL_NormalisedValue_main
import Theorems.hex_7c.hex_08.Thm_GlobalTheory_CompanionTheory_SW_CocW_main
import Theorems.hex_7b.hex_e7.Thm_GlobalTheory_CompanionTheory_SW_Core_StdChar_main
import Theorems.hex_14.hex_4d.Thm_GlobalTheory_CompanionTheory_ThetaGLLen_main
import Theorems.hex_49.hex_03.Thm_GlobalTheory_CompanionTheory_ThetaK_polRe_of2T
import Theorems.hex_c8.hex_be.Thm_GlobalTheory_CompanionTheory_Twist_FockLogDeriv_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_dd.hex_c0.Thm_GlobalTheory_IntegerScalarIntegral_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_61.hex_f6.Thm_GlobalTheory_IsotropicVectorExistence_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_db.hex_eb.Thm_GlobalTheory_IterativeScalingBound_main
import Theorems.hex_b8.hex_5e.Thm_GlobalTheory_LatOpenCpt_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_49.hex_c9.Thm_GlobalTheory_LowerTriangularMul_main
import Theorems.hex_18.hex_aa.Thm_GlobalTheory_MatrixEntryBound_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_1a.hex_cf.Thm_GlobalTheory_Published_HeckeLEntireAndNonzeroAtOne_holds
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_ca.hex_a2.Thm_GlobalTheory_QuotientCardinality_main
import Theorems.hex_69.hex_27.Thm_GlobalTheory_SchrodingerUniq_main
import Theorems.hex_c4.hex_19.Thm_GlobalTheory_SchwartzTranslate_main
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_00.hex_70.Thm_GlobalTheory_ThK_Dbl_Inert_main
import Theorems.hex_93.hex_64.Thm_GlobalTheory_ThK_Dbl_badFactor
import Theorems.hex_89.hex_6d.Thm_GlobalTheory_ThK_Dbl_boxSecX_of
import Theorems.hex_ba.hex_a4.Thm_GlobalTheory_ThK_Dbl_cptAll_of
import Theorems.hex_95.hex_98.Thm_GlobalTheory_ThK_Dbl_dProd
import Theorems.hex_97.hex_f4.Thm_GlobalTheory_ThK_Dbl_dblX
import Theorems.hex_4b.hex_36.Thm_GlobalTheory_ThK_Dbl_eisContinues_of
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_ThK_Dbl_eulerProd
import Theorems.hex_71.hex_28.Thm_GlobalTheory_ThK_Dbl_finLevel
import Theorems.hex_77.hex_03.Thm_GlobalTheory_ThK_Dbl_frameConj
import Theorems.hex_7f.hex_44.Thm_GlobalTheory_ThK_Dbl_hgtEx
import Theorems.hex_c3.hex_0b.Thm_GlobalTheory_ThK_Dbl_hgtInt
import Theorems.hex_2b.hex_c8.Thm_GlobalTheory_ThK_Dbl_lInt2
import Theorems.hex_24.hex_17.Thm_GlobalTheory_ThK_Dbl_leviEx
import Theorems.hex_60.hex_a9.Thm_GlobalTheory_ThK_Dbl_locMeas
import Theorems.hex_b5.hex_62.Thm_GlobalTheory_ThK_Dbl_locUnrSplit
import Theorems.hex_19.hex_70.Thm_GlobalTheory_ThK_Dbl_locUnr_of
import Theorems.hex_63.hex_de.Thm_GlobalTheory_ThK_Dbl_nonZeroAn_of
import Theorems.hex_65.hex_55.Thm_GlobalTheory_ThK_Dbl_nonZeroBottom_of_doubling_integral
import Theorems.hex_59.hex_e6.Thm_GlobalTheory_ThK_Dbl_normZeta_of
import Theorems.hex_2c.hex_94.Thm_GlobalTheory_ThK_Dbl_polDense
import Theorems.hex_7b.hex_8a.Thm_GlobalTheory_ThK_Dbl_polSch
import Theorems.hex_2e.hex_f8.Thm_GlobalTheory_ThK_Dbl_realInv_of
import Theorems.hex_e7.hex_72.Thm_GlobalTheory_ThK_Dbl_schToPol_of
import Theorems.hex_10.hex_6d.Thm_GlobalTheory_ThK_Dbl_stab2Cpt
import Theorems.hex_af.hex_2b.Thm_GlobalTheory_ThK_Dbl_swFullX_of
import Theorems.hex_d5.hex_d1.Thm_GlobalTheory_ThK_Dbl_toSo_of
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_0d.hex_d2.Thm_GlobalTheory_WeilSchrodingerHerm_main
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_50.hex_0f.Thm_P2M_PositivityTheory_ThKCT_soEv_of__1dcfd395f60e
import Theorems.hex_ab.hex_d3.Thm_P2M_PositivityTheory_ThKG_endA__of_30cb5dc580b6
import Theorems.hex_78.hex_9a.Thm_P2M_PositivityTheory_ThKG_endB__of_09705731da5f
import Theorems.hex_41.hex_5e.Thm_PI_IntAdCpctOpenWork_main
import Theorems.hex_00.hex_f7.Thm_PI_LocGlobInclWork_main
import Theorems.hex_dc.hex_74.Thm_PositivityTheory_HoweDualityUnitaryAlt_polRe_of2T
import Theorems.hex_91.hex_d4.Thm_PositivityTheory_KCo_dictSt_of
import Theorems.hex_37.hex_e7.Thm_PositivityTheory_KCo_section_statement
import Theorems.hex_b4.hex_bd.Thm_PositivityTheory_KRealA_i_actslaws
import Theorems.hex_ed.hex_68.Thm_PositivityTheory_KRealA_i_fockex
import Theorems.hex_8c.hex_a2.Thm_PositivityTheory_KRealA_i_frameex
import Theorems.hex_2d.hex_6c.Thm_PositivityTheory_KRealA_i_vacline
import Theorems.hex_57.hex_18.Thm_PositivityTheory_Mix_mixW_closed
import Theorems.hex_e1.hex_24.Thm_PositivityTheory_Mix_mixX_closed
import Theorems.hex_fc.hex_bf.Thm_PositivityTheory_Mix_pure_tensor_estimates_holds
import Theorems.hex_4d.hex_cc.Thm_PositivityTheory_RL_Up_main
import Theorems.hex_b3.hex_1f.Thm_PositivityTheory_RL_derEx
import Theorems.hex_45.hex_e7.Thm_PositivityTheory_RL_lieFirst
import Theorems.hex_c0.hex_d8.Thm_PositivityTheory_Sph_Tr_endAB_sph
import Theorems.hex_a9.hex_d2.Thm_PositivityTheory_Sph_maxFinT_of
import Theorems.hex_a5.hex_78.Thm_PositivityTheory_Sph_theta_kills_cusp_forms_spherical
import Theorems.hex_92.hex_71.Thm_PositivityTheory_ThKCT_Ext_genAniso
import Theorems.hex_4f.hex_f1.Thm_PositivityTheory_ThKCT_Ext_genBig
import Theorems.hex_a8.hex_99.Thm_PositivityTheory_ThKCT_Ker_mixAB_of
import Theorems.hex_4c.hex_61.Thm_PositivityTheory_ThKCT_ctBigCone_of
import Theorems.hex_88.hex_58.Thm_PositivityTheory_ThKCT_ctBigZero_of
import Theorems.hex_fc.hex_2a.Thm_PositivityTheory_ThKCT_ctSmallZero_of
import Theorems.hex_cc.hex_df.Thm_PositivityTheory_ThKCT_ct_all
import Theorems.hex_5c.hex_59.Thm_PositivityTheory_ThKCT_evAdm_of
import Theorems.hex_1c.hex_38.Thm_PositivityTheory_ThKCT_evUniq_of
import Theorems.hex_2b.hex_01.Thm_PositivityTheory_ThKCT_iwaEx_of
import Theorems.hex_11.hex_c7.Thm_PositivityTheory_ThKCT_kFinData_of
import Theorems.hex_a8.hex_90.Thm_PositivityTheory_ThKCT_linEx_of
import Theorems.hex_18.hex_4a.Thm_PositivityTheory_ThKCT_low_of
import Theorems.hex_32.hex_79.Thm_PositivityTheory_ThKCT_schInt
import Theorems.hex_ef.hex_77.Thm_PositivityTheory_ThKCT_slice_of
import Theorems.hex_1c.hex_6c.Thm_PositivityTheory_ThKCT_soStab_of
import Theorems.hex_59.hex_a8.Thm_PositivityTheory_ThKCT_splitInv2_of
import Theorems.hex_d0.hex_ba.Thm_PositivityTheory_ThKCT_stabDec_of
import Theorems.hex_41.hex_75.Thm_PositivityTheory_ThKCT_thetaExp
import Theorems.hex_00.hex_22.Thm_PositivityTheory_ThKCT_unipEx_of
import Theorems.hex_1e.hex_e3.Thm_PositivityTheory_ThKClose_domWeil_of
import Theorems.hex_ad.hex_27.Thm_PositivityTheory_ThKClose_matchEx_of
import Theorems.hex_9e.hex_e6.Thm_PositivityTheory_ThKClose_soSemi_of
import Theorems.hex_ab.hex_b3.Thm_PositivityTheory_ThKClose_swAnisoX_of
import Theorems.hex_ac.hex_6b.Thm_PositivityTheory_ThKEnd_Comp_PR_polRange_of
import Theorems.hex_9a.hex_53.Thm_PositivityTheory_ThKEnd_Comp_SoL_linEx_of
import Theorems.hex_90.hex_63.Thm_PositivityTheory_ThKEst_LinDerPf_main
import Theorems.hex_13.hex_3a.Thm_PositivityTheory_ThKEst_RealFourierCoefficientBounds_main
import Theorems.hex_28.hex_ca.Thm_PositivityTheory_ThKEst_Sq_sqInt_of_leaves
import Theorems.hex_a0.hex_24.Thm_PositivityTheory_ThKEst_Sq_triplePair_holds
import Theorems.hex_7d.hex_4f.Thm_PositivityTheory_ThKEst_domWeilU
import Theorems.hex_1c.hex_a2.Thm_PositivityTheory_ThKEst_epsOf_of
import Theorems.hex_f3.hex_28.Thm_PositivityTheory_ThKEst_finVolU
import Theorems.hex_6d.hex_75.Thm_PositivityTheory_ThKEst_grpTop_of
import Theorems.hex_da.hex_27.Thm_PositivityTheory_ThKEst_iCont
import Theorems.hex_b0.hex_86.Thm_PositivityTheory_ThKEst_kDecay
import Theorems.hex_ce.hex_db.Thm_PositivityTheory_ThKEst_latCpt_of
import Theorems.hex_54.hex_d3.Thm_PositivityTheory_ThKEst_latFull
import Theorems.hex_ac.hex_1c.Thm_PositivityTheory_ThKEst_latTor
import Theorems.hex_f0.hex_1b.Thm_PositivityTheory_ThKEst_siegelAll_of
import Theorems.hex_e4.hex_fe.Thm_PositivityTheory_ThKEst_soCont
import Theorems.hex_05.hex_68.Thm_PositivityTheory_ThKEst_soDecay
import Theorems.hex_45.hex_90.Thm_PositivityTheory_ThKEst_soFin_of
import Theorems.hex_4f.hex_0e.Thm_PositivityTheory_ThKEst_soSemiU
import Theorems.hex_b4.hex_34.Thm_PositivityTheory_ThKEst_sqAll
import Theorems.hex_f2.hex_4e.Thm_PositivityTheory_ThKEst_sqSo
import Theorems.hex_fa.hex_f5.Thm_PositivityTheory_ThKEst_weilConv
import Theorems.hex_ac.hex_70.Thm_PositivityTheory_ThKF0_actsEx
import Theorems.hex_02.hex_7e.Thm_PositivityTheory_ThKF0_evaluation_at_zero_and_cone
import Theorems.hex_d5.hex_7a.Thm_PositivityTheory_ThKF0_thetaBasic
import Theorems.hex_97.hex_da.Thm_PositivityTheory_ThKF_A_archOp
import Theorems.hex_20.hex_ca.Thm_PositivityTheory_ThKF_A_archUniq
import Theorems.hex_01.hex_4f.Thm_PositivityTheory_ThKF_Unit_radMax_of
import Theorems.hex_79.hex_6c.Thm_PositivityTheory_ThKF_anAll_of
import Theorems.hex_53.hex_7f.Thm_PositivityTheory_ThKF_cartanMove_of
import Theorems.hex_b7.hex_f3.Thm_PositivityTheory_ThKF_cartan_conjugacy_holds
import Theorems.hex_ea.hex_5d.Thm_PositivityTheory_ThKF_factor_of
import Theorems.hex_3a.hex_29.Thm_PositivityTheory_ThKF_iLeft
import Theorems.hex_19.hex_41.Thm_PositivityTheory_ThKF_polCount_of_derEx
import Theorems.hex_22.hex_0a.Thm_PositivityTheory_ThKF_unimodularity_holds
import Theorems.hex_6c.hex_33.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_archimedean_multiplicity_one_of_lie
import Theorems.hex_c1.hex_7a.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_realUniq
import Theorems.hex_f0.hex_62.Thm_PositivityTheory_ThKG_Loc_Bump_archCone_of
import Theorems.hex_2b.hex_8f.Thm_PositivityTheory_ThKG_Loc_Bump_archDict_of
import Theorems.hex_87.hex_a3.Thm_PositivityTheory_ThKG_Loc_Bump_archHeis_of
import Theorems.hex_9b.hex_cd.Thm_PositivityTheory_ThKG_Loc_Bump_bumpA_fin
import Theorems.hex_4c.hex_2c.Thm_PositivityTheory_ThKG_Loc_Bump_bumpB_fin
import Theorems.hex_e1.hex_1d.Thm_PositivityTheory_ThKG_Loc_Cone_Id_idealId0
import Theorems.hex_bf.hex_3c.Thm_PositivityTheory_ThKG_Loc_Cone_coneFac_all
import Theorems.hex_c5.hex_51.Thm_PositivityTheory_ThKG_Loc_Cone_ideleFub
import Theorems.hex_ab.hex_5f.Thm_PositivityTheory_ThKG_Loc_Cone_measEx_of
import Theorems.hex_76.hex_9a.Thm_PositivityTheory_ThKG_Loc_Cone_vacFixX_of
import Theorems.hex_41.hex_b9.Thm_PositivityTheory_ThKG_Loc_FL_fLocB_of
import Theorems.hex_ee.hex_5e.Thm_PositivityTheory_ThKG_Loc_hyp_of
import Theorems.hex_96.hex_70.Thm_PositivityTheory_ThKG_Loc_locA_of
import Theorems.hex_e9.hex_fa.Thm_PositivityTheory_ThKG_Loc_locB_of
import Theorems.hex_09.hex_81.Thm_PositivityTheory_ThKG_Loc_unramifiedProportional_holds
import Theorems.hex_ff.hex_a3.Thm_PositivityTheory_ThKG_StdDict_dictX
import Theorems.hex_12.hex_a9.Thm_PositivityTheory_ThKG_Std_stdA
import Theorems.hex_0f.hex_d0.Thm_PositivityTheory_ThKG_Std_stdB
import Theorems.hex_97.hex_7b.Thm_PositivityTheory_ThKG_Tow_leviEx
import Theorems.hex_ab.hex_da.Thm_PositivityTheory_ThKG_Tow_modelEx
import Theorems.hex_8c.hex_d0.Thm_PositivityTheory_ThKG_Tow_pairEx_of
import Theorems.hex_e4.hex_15.Thm_PositivityTheory_ThKG_Tow_planeEx
import Theorems.hex_df.hex_fb.Thm_PositivityTheory_ThKG_Tow_planeHerm
import Theorems.hex_49.hex_ec.Thm_PositivityTheory_ThKG_Tow_stabEx
import Theorems.hex_4e.hex_66.Thm_PositivityTheory_ThKG_Tow_towerA_of
import Theorems.hex_2d.hex_e8.Thm_PositivityTheory_ThKG_Tow_towerB_of
import Theorems.hex_b1.hex_bb.Thm_PositivityTheory_ThKG_agree_of_leaves
import Theorems.hex_fe.hex_5c.Thm_PositivityTheory_ThKH_Locpair_locPairEx
import Theorems.hex_7a.hex_9f.Thm_PositivityTheory_ThKH_Locpair_locUPairEx
import Theorems.hex_a1.hex_47.Thm_PositivityTheory_ThKR_Join_joinTri_of
import Theorems.hex_16.hex_4d.Thm_PositivityTheory_ThKR_polynomial_vanishing_of_compactness
import Theorems.hex_31.hex_11.Thm_PositivityTheory_ThK_Close_facNe
import Theorems.hex_dc.hex_2d.Thm_PositivityTheory_ThK_SplitDict_dictX
import Theorems.hex_7c.hex_7e.Thm_PositivityTheory_ThK_kFin_of
import Theorems.hex_28.hex_87.Thm_PositivityTheory_ThK_siegel_transport
import Theorems.hex_b3.hex_58.Thm_PositivityTheory_ThK_split_character_fixes_evaluation
import Theorems.hex_0b.hex_63.Thm_UpperTheory_Reformulated_B_DYhb7_main
import Theorems.hex_8d.hex_b1.Thm_UpperTheory_Reformulated_B_DYhd6_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main
import Theorems.hex_bf.hex_f3.Thm_UpperTheory_Reformulated_B_Yhd7_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.Sph.Tr
theorem _root_.solution
    (hKCo : PositivityTheory.KCo.DictSt → GlobalTheory.ThK.KCoinv)
    (hSo : GlobalTheory.ThK.KFin → PositivityTheory.ThKF.SoCoinv)
    (hH1Ram : PositivityTheory.ThKG.Loc.RamifiedMultiplicityOne)
    (hFinRam : PositivityTheory.ThK.FinRam)
    (hFinSplit : PositivityTheory.ThK.FinSplit)
    (hSph : PositivityTheory.Sph.SphTri)
    (hFinInert : PositivityTheory.ThK.FinInert)
    (h_GlobalTheory_RealLift_LieSecond : GlobalTheory.RealLift.LieSecond)
    (h_Weil6_ThKF_ArchLie : PositivityTheory.ThKF.ArchLie)
    (h_GlobalTheory_ThK_KReal : GlobalTheory.ThK.KReal)
    (hSiegelSet : GlobalTheory.Published.SiegelSetUnitary)
    (h_GlobalTheory_ThK_Dbl_EisBL : GlobalTheory.ThK.Dbl.EisBL)
    (h_GlobalTheory_ThK_Dbl_SiegelWeilStd : GlobalTheory.ThK.Dbl.SiegelWeilStd)
    (h_Weil6_ThKG_Tow_WeilEx : PositivityTheory.ThKG.Tow.WeilEx) :
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ThetaIntegralsAgree ∧ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.LocalMatching := by
  have h_GlobalTheory_ThK_EvZero : GlobalTheory.ThK.EvZero := (PositivityTheory.ThKF0.evaluation_at_zero_and_cone).1
  have h_GlobalTheory_ThK_EvCone : GlobalTheory.ThK.EvCone := (PositivityTheory.ThKF0.evaluation_at_zero_and_cone).2
  have h_GlobalTheory_ThK_StabEx : GlobalTheory.ThK.StabEx := (PositivityTheory.ThKG.Tow.stabEx)
  have h_GlobalTheory_ThK_TowerA : GlobalTheory.ThK.TowerA := (PositivityTheory.ThKG.Tow.towerA_of PositivityTheory.ThKG.Tow.planeEx PositivityTheory.ThKG.Tow.modelEx h_Weil6_ThKG_Tow_WeilEx)
  have h_GlobalTheory_ThK_TowerB : GlobalTheory.ThK.TowerB := (PositivityTheory.ThKG.Tow.towerB_of PositivityTheory.ThKG.Tow.planeEx PositivityTheory.ThKG.Tow.modelEx h_Weil6_ThKG_Tow_WeilEx)
  have h_GlobalTheory_ThK_FacNe : GlobalTheory.ThK.FacNe := (PositivityTheory.ThK.Close.facNe)
  have h_Weil6_KCo_DictX : PositivityTheory.KCo.DictX := (PositivityTheory.ThKG.StdDict.dictX)
  have h_Weil6_KCo_SecSt : PositivityTheory.KCo.SecSt := (PositivityTheory.KCo.section_statement)
  have h_Weil6_KCo_DictSt : PositivityTheory.KCo.DictSt := (PositivityTheory.KCo.dictSt_of h_Weil6_KCo_DictX h_Weil6_KCo_SecSt)
  have h_GlobalTheory_ThK_KCoinv : GlobalTheory.ThK.KCoinv := (hKCo h_Weil6_KCo_DictSt)
  have h_GlobalTheory_ThK_MatchEx : GlobalTheory.ThK.MatchEx := (PositivityTheory.ThKClose.matchEx_of h_GlobalTheory_ThK_KCoinv)
  have h_Weil6_ThKG_LeviEx : PositivityTheory.ThKG.LeviEx := (PositivityTheory.ThKG.Tow.leviEx)
  have h_Weil6_ThKG_PolDense : PositivityTheory.ThKG.PolDense := (GlobalTheory.ThK.Dbl.polDense)
  have h_GlobalTheory_ThK_ThetaBasic : GlobalTheory.ThK.ThetaBasic := (PositivityTheory.ThKF0.thetaBasic)
  have h_GlobalTheory_ThK_WeilConv : GlobalTheory.ThK.WeilConv := (PositivityTheory.ThKEst.weilConv hSiegelSet h_GlobalTheory_ThK_ThetaBasic)
  have h_GlobalTheory_ThK_SoCont : GlobalTheory.ThK.SoCont := (PositivityTheory.ThKEst.soCont hSiegelSet h_GlobalTheory_ThK_ThetaBasic)
  have h_Weil6_ThKG_MixW : PositivityTheory.ThKG.MixW := (PositivityTheory.Mix.mixW_closed)
  have h_Weil6_ThKG_MixX : PositivityTheory.ThKG.MixX := (PositivityTheory.Mix.mixX_closed)
  have h_Weil6_ThKG_Tow_PairEx : PositivityTheory.ThKG.Tow.PairEx := (PositivityTheory.ThKG.Tow.pairEx_of PositivityTheory.ThKG.Tow.modelEx h_Weil6_ThKG_Tow_WeilEx)
  have h_Weil6_ThKG_Tow_PlaneHerm : PositivityTheory.ThKG.Tow.PlaneHerm := (PositivityTheory.ThKG.Tow.planeHerm)
  have h_Weil6_ThKEst_GrpTop : PositivityTheory.ThKEst.GrpTop := (PositivityTheory.ThKEst.grpTop_of)
  have h_Weil6_ThKEst_EpsOf : PositivityTheory.ThKEst.EpsOf := (PositivityTheory.ThKEst.epsOf_of)
  have h_Weil6_ThKEst_TriplePair : PositivityTheory.ThKEst.TriplePair := (PositivityTheory.ThKEst.Sq.triplePair_holds)
  have h_Weil6_ThKEst_DomWeilU : PositivityTheory.ThKEst.DomWeilU := (PositivityTheory.ThKEst.domWeilU hSiegelSet)
  have h_Weil6_ThKEst_DomWeil : PositivityTheory.ThKEst.DomWeil := (PositivityTheory.ThKClose.domWeil_of h_Weil6_ThKEst_DomWeilU)
  have h_Weil6_ThKEst_SoSemiU : PositivityTheory.ThKEst.SoSemiU := (PositivityTheory.ThKEst.soSemiU hSiegelSet)
  have h_Weil6_ThKEst_SoSemi : PositivityTheory.ThKEst.SoSemi := (PositivityTheory.ThKClose.soSemi_of h_Weil6_ThKEst_SoSemiU)
  have h_GlobalTheory_ThK_SoDecay : GlobalTheory.ThK.SoDecay := (PositivityTheory.ThKEst.soDecay hSiegelSet)
  have h_Weil6_ThKEst_FinVolU : PositivityTheory.ThKEst.FinVolU := (PositivityTheory.ThKEst.finVolU)
  have h_Weil6_ThKEst_SoFin : PositivityTheory.ThKEst.SoFin := (PositivityTheory.ThKEst.soFin_of)
  have h_Weil6_ThKCT_Ext : PositivityTheory.ThKCT.Ext := ⟨h_Weil6_ThKG_MixW, h_Weil6_ThKG_MixX, h_GlobalTheory_ThK_ThetaBasic, h_GlobalTheory_ThK_EvZero, h_GlobalTheory_ThK_EvCone, h_GlobalTheory_ThK_StabEx, h_Weil6_ThKG_Tow_PairEx, h_Weil6_ThKG_Tow_PlaneHerm, h_Weil6_ThKEst_GrpTop, h_Weil6_ThKEst_EpsOf, h_Weil6_ThKEst_TriplePair, h_GlobalTheory_ThK_WeilConv, h_Weil6_ThKEst_DomWeil, h_Weil6_ThKEst_SoSemi, h_GlobalTheory_ThK_SoDecay, h_Weil6_ThKEst_FinVolU, h_Weil6_ThKEst_SoFin⟩
  have h_GlobalTheory_ThK_SplitEx : GlobalTheory.ThK.SplitEx := (PositivityTheory.ThKCT.ct_all h_Weil6_ThKCT_Ext).2.1
  have h_Weil6_ThKCT_GenBig : PositivityTheory.ThKCT.GenBig := (PositivityTheory.ThKCT.Ext.genBig h_Weil6_ThKCT_Ext)
  have h_Weil6_ThKCT_GenAniso : PositivityTheory.ThKCT.GenAniso := (PositivityTheory.ThKCT.Ext.genAniso h_Weil6_ThKCT_Ext)
  have h_Weil6_ThKCT_KFinData : PositivityTheory.ThKCT.KFinData := (PositivityTheory.ThKCT.kFinData_of h_GlobalTheory_ThK_StabEx)
  have h_Weil6_ThKCT_IwaEx : PositivityTheory.ThKCT.IwaEx := (PositivityTheory.ThKCT.iwaEx_of h_GlobalTheory_ThK_StabEx)
  have h_Weil6_ThKCT_UnipEx : PositivityTheory.ThKCT.UnipEx := (PositivityTheory.ThKCT.unipEx_of)
  have h_GlobalTheory_ThK_CTBigZero : GlobalTheory.ThK.CTBigZero := (PositivityTheory.ThKCT.ctBigZero_of h_Weil6_ThKCT_GenBig h_Weil6_ThKCT_GenAniso h_Weil6_ThKCT_KFinData h_GlobalTheory_ThK_StabEx h_Weil6_ThKCT_IwaEx h_Weil6_ThKG_Tow_PairEx h_Weil6_ThKG_Tow_PlaneHerm h_GlobalTheory_ThK_EvCone h_Weil6_ThKCT_UnipEx h_Weil6_ThKEst_TriplePair)
  have h_GlobalTheory_ThK_CTSmallZero : GlobalTheory.ThK.CTSmallZero := (PositivityTheory.ThKCT.ctSmallZero_of h_Weil6_ThKCT_GenAniso h_Weil6_ThKCT_KFinData h_GlobalTheory_ThK_StabEx h_Weil6_ThKEst_TriplePair)
  have h_GlobalTheory_ThK_CTBigCone : GlobalTheory.ThK.CTBigCone := (PositivityTheory.ThKCT.ctBigCone_of h_Weil6_ThKCT_GenBig h_Weil6_ThKCT_KFinData h_Weil6_ThKCT_IwaEx h_Weil6_ThKG_Tow_PairEx h_GlobalTheory_ThK_EvZero h_Weil6_ThKCT_UnipEx h_Weil6_ThKEst_TriplePair)
  have h_GlobalTheory_ThK_CTSmallCone : GlobalTheory.ThK.CTSmallCone := (PositivityTheory.ThKCT.ct_all h_Weil6_ThKCT_Ext).2.2.2.2.2
  have h_Weil6_ThKF_ILeft : PositivityTheory.ThKF.ILeft := (PositivityTheory.ThKF.iLeft h_GlobalTheory_ThK_ThetaBasic)
  have h_GlobalTheory_ThK_AnAll : GlobalTheory.ThK.AnAll := (PositivityTheory.ThKF.anAll_of h_GlobalTheory_ThK_WeilConv h_GlobalTheory_ThK_KCoinv h_Weil6_ThKF_ILeft)
  have h_Weil6_ThKF_LocUPairEx : PositivityTheory.ThKF.LocUPairEx := (PositivityTheory.ThKH.Locpair.locUPairEx)
  have h_Weil6_ThKF_MaxFin : PositivityTheory.HoweDualityUnitaryAlt.MaxFinT := PositivityTheory.Sph.maxFinT_of hSph
  have h_Weil6_ThKF_ArchOp : PositivityTheory.ThKF.ArchOp := (PositivityTheory.ThKF.A.archOp)
  have h_Weil6_ThKF_ArchUniq : PositivityTheory.ThKF.ArchUniq := (PositivityTheory.ThKF.A.archUniq)
  have h_GlobalTheory_RealLift_DerEx : GlobalTheory.RealLift.DerEx := (PositivityTheory.RL.derEx)
  have h_GlobalTheory_RealLift_FockEx : GlobalTheory.RealLift.FockEx := (PositivityTheory.KRealA.i_fockex h_GlobalTheory_RealLift_DerEx)
  have h_GlobalTheory_RealLift_ActsLaws : GlobalTheory.RealLift.ActsLaws := (PositivityTheory.KRealA.i_actslaws)
  have h_GlobalTheory_RealLift_VacLine : GlobalTheory.RealLift.VacLine := (PositivityTheory.KRealA.i_vacline h_GlobalTheory_RealLift_DerEx)
  have h_GlobalTheory_RealLift_PolRange : GlobalTheory.RealLift.PolRange := (PositivityTheory.ThKEnd.Comp.PR.polRange_of h_GlobalTheory_RealLift_ActsLaws h_GlobalTheory_RealLift_DerEx h_GlobalTheory_RealLift_VacLine)
  have h_GlobalTheory_RealLift_LieFirst : GlobalTheory.RealLift.LieFirst := (PositivityTheory.RL.lieFirst h_GlobalTheory_RealLift_LieSecond)
  have h_Weil6_ThKR_JoinTri : PositivityTheory.ThKR.JoinTri := PositivityTheory.ThKR.Join.joinTri_of h_GlobalTheory_RealLift_FockEx h_GlobalTheory_RealLift_PolRange h_GlobalTheory_RealLift_LieFirst h_GlobalTheory_RealLift_LieSecond
  have h_Weil6_ThKF_PolCount : PositivityTheory.ThKF.PolCount := (PositivityTheory.ThKF.polCount_of_derEx h_GlobalTheory_RealLift_DerEx)
  have h_Weil6_ThKF_CartanConj : PositivityTheory.ThKF.CartanConj := (PositivityTheory.ThKF.cartan_conjugacy_holds)
  have h_Weil6_ThKF_CartanMove : PositivityTheory.ThKF.CartanMove := (PositivityTheory.ThKF.cartanMove_of h_Weil6_ThKF_ArchOp)
  have h_GlobalTheory_ThK_PolRe : GlobalTheory.ThK.PolRe := (PositivityTheory.HoweDualityUnitaryAlt.polRe_of2T h_Weil6_ThKR_JoinTri h_Weil6_ThKF_MaxFin h_Weil6_ThKF_ArchOp h_Weil6_ThKF_ArchLie h_Weil6_ThKF_ArchUniq h_Weil6_ThKF_PolCount h_Weil6_ThKF_CartanConj h_Weil6_ThKF_CartanMove h_GlobalTheory_ThK_KCoinv h_Weil6_ThKF_ILeft)
  have h_GlobalTheory_ThK_Dbl_LInt2 : GlobalTheory.ThK.Dbl.LInt2 := GlobalTheory.ThK.Dbl.lInt2
  have h_GlobalTheory_ThK_Dbl_HgtEx : GlobalTheory.ThK.Dbl.HgtEx := (GlobalTheory.ThK.Dbl.hgtEx)
  have h_GlobalTheory_ThK_Dbl_FrameConj : GlobalTheory.ThK.Dbl.FrameConj := (GlobalTheory.ThK.Dbl.frameConj)
  have h_GlobalTheory_ThK_Dbl_FinLevel : GlobalTheory.ThK.Dbl.FinLevel := (GlobalTheory.ThK.Dbl.finLevel)
  have h_GlobalTheory_ThK_Dbl_Stab2Cpt : GlobalTheory.ThK.Dbl.Stab2Cpt := (GlobalTheory.ThK.Dbl.stab2Cpt)
  have h_GlobalTheory_ThK_Dbl_SWAnisoX : GlobalTheory.ThK.Dbl.SWAnisoX := (PositivityTheory.ThKClose.swAnisoX_of h_GlobalTheory_ThK_Dbl_SiegelWeilStd h_GlobalTheory_ThK_Dbl_FrameConj h_GlobalTheory_ThK_Dbl_FinLevel h_GlobalTheory_ThK_Dbl_Stab2Cpt)
  have h_GlobalTheory_ThK_Dbl_EisContinues : GlobalTheory.ThK.Dbl.EisContinues := (GlobalTheory.ThK.Dbl.eisContinues_of h_GlobalTheory_ThK_Dbl_EisBL h_GlobalTheory_ThK_Dbl_FrameConj)
  have h_GlobalTheory_ThK_Dbl_BoxSecX : GlobalTheory.ThK.Dbl.BoxSecX := (GlobalTheory.ThK.Dbl.boxSecX_of h_GlobalTheory_ThK_Dbl_FinLevel h_GlobalTheory_ThK_Dbl_Stab2Cpt)
  have h_GlobalTheory_ThK_Dbl_SWFullX : GlobalTheory.ThK.Dbl.SWFullX := (GlobalTheory.ThK.Dbl.swFullX_of h_GlobalTheory_ThK_Dbl_SWAnisoX h_GlobalTheory_ThK_Dbl_EisContinues h_GlobalTheory_ThK_Dbl_BoxSecX)
  have h_GlobalTheory_ThK_Dbl_DblX : GlobalTheory.ThK.Dbl.DblX := (GlobalTheory.ThK.Dbl.dblX)
  have h_GlobalTheory_ThK_Dbl_HgtInt : GlobalTheory.ThK.Dbl.HgtInt := (GlobalTheory.ThK.Dbl.hgtInt)
  have h_Weil6_ThKEst_SiegelAll : PositivityTheory.ThKEst.SiegelAll := (PositivityTheory.ThKEst.siegelAll_of hSiegelSet)
  have h_Weil6_ThKF_Unimod : PositivityTheory.ThKF.Unimod := (PositivityTheory.ThKF.unimodularity_holds)
  have h_GlobalTheory_ThK_Dbl_CptAll : GlobalTheory.ThK.Dbl.CptAll := (GlobalTheory.ThK.Dbl.cptAll_of h_Weil6_ThKEst_GrpTop h_Weil6_ThKEst_EpsOf h_Weil6_ThKEst_SiegelAll h_Weil6_ThKEst_FinVolU h_Weil6_ThKF_Unimod)
  have h_GlobalTheory_ThK_Dbl_PolSch : GlobalTheory.ThK.Dbl.PolSch := (GlobalTheory.ThK.Dbl.polSch)
  have h_GlobalTheory_ThK_Dbl_NormZeta : GlobalTheory.ThK.Dbl.NormZeta := (GlobalTheory.ThK.Dbl.normZeta_of h_GlobalTheory_ThK_Dbl_SWFullX h_GlobalTheory_ThK_Dbl_BoxSecX h_GlobalTheory_ThK_Dbl_DblX h_GlobalTheory_ThK_Dbl_HgtEx h_GlobalTheory_ThK_Dbl_HgtInt h_GlobalTheory_ThK_Dbl_Stab2Cpt h_GlobalTheory_ThK_Dbl_CptAll h_GlobalTheory_ThK_ThetaBasic h_GlobalTheory_ThK_Dbl_PolSch)
  have h_GlobalTheory_ThK_Dbl_EulerProd : GlobalTheory.ThK.Dbl.EulerProd := (GlobalTheory.ThK.Dbl.eulerProd)
  have h_GlobalTheory_ThK_Dbl_LocMeas : GlobalTheory.ThK.Dbl.LocMeas := (GlobalTheory.ThK.Dbl.locMeas)
  have h_GlobalTheory_ThK_Dbl_LocUnrSplit : GlobalTheory.ThK.Dbl.LocUnrSplit := (GlobalTheory.ThK.Dbl.locUnrSplit)
  have h_GlobalTheory_ThK_Dbl_LocUnrInert : GlobalTheory.ThK.Dbl.LocUnrInert := (GlobalTheory.ThK.Dbl.Inert.main)
  have h_GlobalTheory_ThK_Dbl_LocUnr : GlobalTheory.ThK.Dbl.LocUnr := (GlobalTheory.ThK.Dbl.locUnr_of h_GlobalTheory_ThK_Dbl_LocUnrSplit h_GlobalTheory_ThK_Dbl_LocUnrInert)
  have h_GlobalTheory_ThK_Dbl_BadFactor : GlobalTheory.ThK.Dbl.BadFactor := (GlobalTheory.ThK.Dbl.badFactor)
  have h_GlobalTheory_ThK_Dbl_RealInv : GlobalTheory.ThK.Dbl.RealInv := (GlobalTheory.ThK.Dbl.realInv_of h_Weil6_ThKF_ArchOp)
  have h_GlobalTheory_ThK_Dbl_DProd : GlobalTheory.ThK.Dbl.DProd := (GlobalTheory.ThK.Dbl.dProd)
  have h_GlobalTheory_ThK_Dbl_NonZeroBot : GlobalTheory.ThK.Dbl.NonZeroBot := (GlobalTheory.ThK.Dbl.nonZeroBottom_of_doubling_integral h_GlobalTheory_ThK_KReal h_GlobalTheory_ThK_Dbl_LInt2 h_GlobalTheory_ThK_Dbl_HgtEx h_GlobalTheory_ThK_Dbl_NormZeta h_GlobalTheory_ThK_Dbl_EulerProd h_GlobalTheory_ThK_Dbl_LocMeas h_GlobalTheory_ThK_Dbl_LocUnr h_GlobalTheory_ThK_Dbl_BadFactor h_GlobalTheory_ThK_Dbl_RealInv h_GlobalTheory_ThK_Dbl_DProd)
  have h_GlobalTheory_ThK_Dbl_SchToPol : GlobalTheory.ThK.Dbl.SchToPol := (GlobalTheory.ThK.Dbl.schToPol_of h_GlobalTheory_ThK_WeilConv)
  have h_GlobalTheory_ThK_Dbl_LeviEx : GlobalTheory.ThK.Dbl.LeviEx := (GlobalTheory.ThK.Dbl.leviEx)
  have h_Weil6_ThK_FinRam : PositivityTheory.ThK.FinRam := (hFinRam)
  have h_Weil6_ThK_FinSplit : PositivityTheory.ThK.FinSplit := (hFinSplit)
  have h_Weil6_ThK_FinInert : PositivityTheory.ThK.FinInert := (hFinInert)
  have h_GlobalTheory_ThK_KFin : GlobalTheory.ThK.KFin := (PositivityTheory.ThK.kFin_of h_Weil6_ThK_FinRam h_Weil6_ThK_FinSplit h_Weil6_ThK_FinInert)
  have h_GlobalTheory_ThK_Dbl_ToSo : GlobalTheory.ThK.Dbl.ToSo := (GlobalTheory.ThK.Dbl.toSo_of h_GlobalTheory_ThK_KReal h_GlobalTheory_ThK_KFin h_GlobalTheory_ThK_KCoinv h_GlobalTheory_ThK_ThetaBasic h_GlobalTheory_ThK_Dbl_CptAll)
  have h_GlobalTheory_ThK_NonZeroAn : GlobalTheory.ThK.NonZeroAn := (GlobalTheory.ThK.Dbl.nonZeroAn_of h_GlobalTheory_ThK_Dbl_NonZeroBot h_GlobalTheory_ThK_TowerA h_GlobalTheory_ThK_TowerB h_GlobalTheory_ThK_EvZero h_GlobalTheory_ThK_CTBigZero h_GlobalTheory_ThK_CTSmallZero h_GlobalTheory_ThK_Dbl_SchToPol h_GlobalTheory_ThK_Dbl_PolSch h_GlobalTheory_ThK_Dbl_LeviEx h_GlobalTheory_ThK_SplitEx h_GlobalTheory_ThK_Dbl_ToSo)
  have h_GlobalTheory_ThK_KDecay : GlobalTheory.ThK.KDecay := (PositivityTheory.ThKEst.kDecay hSiegelSet h_GlobalTheory_ThK_ThetaBasic)
  have h_Weil6_ThKEst_SqAll : PositivityTheory.ThKEst.SqAll := (PositivityTheory.ThKEst.sqAll)
  have h_Weil6_ThKEst_SqSo : PositivityTheory.ThKEst.SqSo := (PositivityTheory.ThKEst.sqSo)
  have h_Weil6_ThKEst_LatCpt : PositivityTheory.ThKEst.LatCpt := (PositivityTheory.ThKEst.latCpt_of)
  have h_Weil6_ThKEst_LatTor : PositivityTheory.ThKEst.LatTor := (PositivityTheory.ThKEst.latTor)
  have h_Weil6_ThKEst_LatFull : PositivityTheory.ThKEst.LatFull := (PositivityTheory.ThKEst.latFull)
  have h_GlobalTheory_ThK_SqInt : GlobalTheory.ThK.SqInt := (PositivityTheory.ThKEst.Sq.sqInt_of_leaves h_GlobalTheory_ThK_ThetaBasic h_Weil6_ThKEst_GrpTop h_Weil6_ThKEst_EpsOf h_Weil6_ThKEst_SiegelAll h_Weil6_ThKEst_SqAll h_Weil6_ThKEst_SqSo h_Weil6_ThKEst_SoFin h_Weil6_ThKEst_LatCpt h_Weil6_ThKEst_LatTor h_Weil6_ThKEst_LatFull)
  have h_Weil6_ThKF_ICont : PositivityTheory.ThKF.ICont := (PositivityTheory.ThKEst.iCont hSiegelSet h_GlobalTheory_ThK_ThetaBasic)
  have h_Weil6_ThKF_RadMax : PositivityTheory.ThKF.RadMax := (PositivityTheory.ThKF.Unit.radMax_of h_GlobalTheory_RealLift_FockEx h_GlobalTheory_RealLift_PolRange h_GlobalTheory_RealLift_LieFirst h_GlobalTheory_RealLift_LieSecond)
  have h_Weil6_ThK_LocPairEx : PositivityTheory.ThK.LocPairEx := (PositivityTheory.ThKH.Locpair.locPairEx)
  have h_Weil6_ThK_SiegelTransport : PositivityTheory.ThK.SiegelTransport := (PositivityTheory.ThK.siegel_transport)
  have h_Weil6_ThK_LinearAct : PositivityTheory.ThK.LinearAct := (PositivityTheory.ThK.split_character_fixes_evaluation)
  have h_Weil6_ThKF_SoCoinv : PositivityTheory.ThKF.SoCoinv := (hSo h_GlobalTheory_ThK_KFin)
  have h_Weil6_ThKF_Kills : PositivityTheory.ThKF.Kills := (PositivityTheory.Sph.theta_kills_cusp_forms_spherical h_GlobalTheory_ThK_ThetaBasic h_GlobalTheory_ThK_WeilConv h_GlobalTheory_ThK_SoCont h_GlobalTheory_ThK_SqInt h_GlobalTheory_ThK_KDecay h_GlobalTheory_ThK_KCoinv h_Weil6_ThKF_ICont h_Weil6_ThKF_ArchOp h_Weil6_ThKF_ArchLie h_Weil6_ThKF_ArchUniq h_Weil6_ThKF_RadMax hSph h_Weil6_ThKR_JoinTri h_Weil6_ThKF_SoCoinv)
  have h_GlobalTheory_ThK_Factor : GlobalTheory.ThK.Factor := (PositivityTheory.ThKF.factor_of h_GlobalTheory_ThK_KDecay h_Weil6_ThKF_Kills)
  have h_GlobalTheory_ThK_PolZero : GlobalTheory.ThK.PolZero := (PositivityTheory.ThKR.polynomial_vanishing_of_compactness h_GlobalTheory_ThK_Dbl_SiegelWeilStd h_GlobalTheory_ThK_Dbl_EisBL GlobalTheory.Published.HeckeLEntireAndNonzeroAtOne_holds h_GlobalTheory_ThK_NonZeroAn h_GlobalTheory_ThK_Factor h_GlobalTheory_ThK_MatchEx h_GlobalTheory_ThK_ThetaBasic h_GlobalTheory_ThK_WeilConv h_GlobalTheory_ThK_KDecay h_Weil6_ThKF_ICont h_Weil6_ThKEst_GrpTop h_Weil6_ThKEst_EpsOf h_Weil6_ThKEst_SiegelAll h_Weil6_ThKEst_FinVolU h_Weil6_ThKF_Unimod)
  have h_Weil6_ThKCT_StabDec : PositivityTheory.ThKCT.StabDec := (PositivityTheory.ThKCT.stabDec_of)
  have h_Weil6_ThKG_Loc_SplitInv2 : PositivityTheory.ThKG.Loc.SplitInv2 := (PositivityTheory.ThKCT.splitInv2_of h_Weil6_ThKCT_UnipEx h_Weil6_ThKCT_StabDec h_GlobalTheory_ThK_ThetaBasic h_Weil6_ThKEst_TriplePair h_Weil6_ThKEst_GrpTop h_Weil6_ThKEst_EpsOf)
  have h_Weil6_ThKG_Loc_Hyp : PositivityTheory.ThKG.Loc.Hyp := (PositivityTheory.ThKG.Loc.hyp_of h_GlobalTheory_ThK_ThetaBasic h_GlobalTheory_ThK_WeilConv h_GlobalTheory_ThK_SoCont h_GlobalTheory_ThK_KDecay h_GlobalTheory_ThK_KCoinv h_Weil6_ThKF_Kills h_Weil6_ThKF_ArchOp h_Weil6_ThKF_ArchLie h_Weil6_ThKF_ArchUniq h_GlobalTheory_ThK_SplitEx h_Weil6_ThKG_Loc_SplitInv2 h_GlobalTheory_ThK_EvZero h_GlobalTheory_ThK_FacNe)
  have h_Weil6_ThKG_Loc_MeasEx : PositivityTheory.ThKG.Loc.MeasEx := (PositivityTheory.ThKG.Loc.Cone.measEx_of h_GlobalTheory_ThK_StabEx)
  have h_Weil6_ThKG_Loc_Cone_IdeleFub : PositivityTheory.ThKG.Loc.Cone.IdeleFub := (PositivityTheory.ThKG.Loc.Cone.ideleFub)
  have h_Weil6_ThKG_Loc_Cone_IdealId0 : PositivityTheory.ThKG.Loc.Cone.IdealId0 := (PositivityTheory.ThKG.Loc.Cone.Id.idealId0)
  have h_Weil6_ThKCT_ThetaExp : PositivityTheory.ThKCT.ThetaExp := (PositivityTheory.ThKCT.thetaExp)
  have h_Weil6_ThKCT_EvUniq : PositivityTheory.ThKCT.EvUniq := (PositivityTheory.ThKCT.evUniq_of h_Weil6_ThKCT_ThetaExp)
  have h_Weil6_ThKCT_MixAB : PositivityTheory.ThKCT.MixAB := (PositivityTheory.ThKCT.Ker.mixAB_of h_Weil6_ThKG_MixW h_Weil6_ThKG_MixX h_GlobalTheory_ThK_EvZero h_Weil6_ThKG_Tow_PairEx h_Weil6_ThKCT_ThetaExp h_Weil6_ThKCT_EvUniq)
  have h_Weil6_ThKCT_SoStab : PositivityTheory.ThKCT.SoStab := (PositivityTheory.ThKCT.soStab_of)
  have h_Weil6_ThKCT_Low : PositivityTheory.ThKCT.Low := (PositivityTheory.ThKCT.low_of)
  have h_Weil6_ThKCT_SoEv : PositivityTheory.ThKCT.SoEv := (PositivityTheory.ThKCT.soEv_of' h_Weil6_ThKCT_Low)
  have h_Weil6_ThKCT_LinEx : PositivityTheory.ThKCT.LinEx := (PositivityTheory.ThKCT.linEx_of)
  have h_Weil6_ThKG_Loc_FLocB : PositivityTheory.ThKG.Loc.FLocB := (PositivityTheory.ThKG.Loc.FL.fLocB_of h_Weil6_ThKG_Loc_Cone_IdeleFub h_Weil6_ThKG_Loc_Cone_IdealId0 h_GlobalTheory_ThK_StabEx h_Weil6_ThKCT_IwaEx h_Weil6_ThKCT_MixAB h_Weil6_ThKEst_TriplePair h_Weil6_ThKCT_SoStab h_Weil6_ThKCT_SoEv h_Weil6_ThKCT_LinEx)
  have h_Weil6_ThKCT_Slice : PositivityTheory.ThKCT.Slice := (PositivityTheory.ThKCT.slice_of)
  have h_Weil6_ThKCT_SchInt : PositivityTheory.ThKCT.SchInt := (PositivityTheory.ThKCT.schInt)
  have h_Weil6_ThKG_Loc_BumpA : PositivityTheory.ThKG.Loc.BumpA := (PositivityTheory.ThKG.Loc.Bump.bumpA_fin h_GlobalTheory_ThK_StabEx h_Weil6_ThKF_ArchOp h_Weil6_ThKCT_Slice h_Weil6_ThKF_ArchUniq h_Weil6_ThKCT_SchInt h_Weil6_ThKCT_MixAB)
  have h_Weil6_ThKG_Loc_BumpB : PositivityTheory.ThKG.Loc.BumpB := (PositivityTheory.ThKG.Loc.Bump.bumpB_fin h_GlobalTheory_ThK_StabEx h_Weil6_ThKF_ArchOp h_Weil6_ThKCT_Slice h_Weil6_ThKF_ArchUniq h_Weil6_ThKCT_SchInt h_Weil6_ThKCT_MixAB)
  have h_Weil6_ThKG_Loc_RealUniq : PositivityTheory.ThKG.Loc.RealUniq := (PositivityTheory.ThKG.CayleyTransformDarboux.realUniq)
  have h_Weil6_ThKG_Loc_H1Unr2 : PositivityTheory.ThKG.Loc.UnramifiedMultiplicityOneProportional := (PositivityTheory.ThKG.Loc.unramifiedProportional_holds)
  have h_Weil6_ThKG_Loc_H1Ram : PositivityTheory.ThKG.Loc.RamifiedMultiplicityOne := (hH1Ram)
  have h_Weil6_ThKG_Loc_H1Inf : PositivityTheory.ThKG.Loc.ArchimedeanMultiplicityOne := (PositivityTheory.ThKG.CayleyTransformDarboux.archimedean_multiplicity_one_of_lie h_GlobalTheory_RealLift_LieFirst h_GlobalTheory_RealLift_LieSecond)
  have h_Weil6_ThKG_Loc_Hyp2 : PositivityTheory.ThKG.Loc.Hyp2 := ⟨h_Weil6_ThKG_Loc_MeasEx, h_Weil6_ThKG_Loc_FLocB, h_Weil6_ThKG_Loc_BumpA, h_Weil6_ThKG_Loc_BumpB, h_Weil6_ThKG_Loc_RealUniq, h_Weil6_ThKG_Loc_H1Unr2, h_Weil6_ThKG_Loc_H1Ram, h_Weil6_ThKG_Loc_H1Inf, h_GlobalTheory_ThK_CTBigZero, h_GlobalTheory_ThK_CTSmallCone, h_GlobalTheory_ThK_CTBigCone, h_GlobalTheory_ThK_CTSmallZero⟩
  have h_GlobalTheory_ThK_ActsEx : GlobalTheory.ThK.ActsEx := (PositivityTheory.ThKF0.actsEx)
  have h_Weil6_Mix_PureSt : PositivityTheory.Mix.PureSt := (PositivityTheory.Mix.pure_tensor_estimates_holds)
  have h_Weil6_ThKG_Loc_Bump_ArchDict : PositivityTheory.ThKG.Loc.Bump.ArchDict := (PositivityTheory.ThKG.Loc.Bump.archDict_of)
  have h_Weil6_ThKG_Loc_Bump_ArchHeis : PositivityTheory.ThKG.Loc.Bump.ArchHeis := (PositivityTheory.ThKG.Loc.Bump.archHeis_of)
  have h_GlobalTheory_RealLift_FrameEx : GlobalTheory.RealLift.FrameEx := (PositivityTheory.KRealA.i_frameex)
  have h_Weil6_ThKCT_EvAdm : PositivityTheory.ThKCT.EvAdm := (PositivityTheory.ThKCT.evAdm_of)
  have h_Weil6_ThKG_Loc_Cone_ArchCone : PositivityTheory.ThKG.Loc.Cone.ArchCone := (PositivityTheory.ThKG.Loc.Bump.archCone_of h_Weil6_ThKG_Loc_Bump_ArchDict h_GlobalTheory_ThK_StabEx h_Weil6_ThKF_ArchOp h_Weil6_ThKCT_Slice h_Weil6_ThKG_Loc_Bump_ArchHeis h_Weil6_ThKF_ArchUniq h_Weil6_ThKCT_SchInt h_GlobalTheory_RealLift_ActsLaws h_GlobalTheory_RealLift_DerEx h_GlobalTheory_RealLift_VacLine h_GlobalTheory_RealLift_FockEx h_GlobalTheory_RealLift_FrameEx h_Weil6_ThKCT_EvAdm h_Weil6_ThKCT_KFinData)
  have h_Weil6_ThKG_Loc_Cone_VacFixX : PositivityTheory.ThKG.Loc.Cone.VacFixX := (PositivityTheory.ThKG.Loc.Cone.vacFixX_of h_GlobalTheory_ThK_StabEx)
  have h_Weil6_ThKG_Loc_ConeFacA : PositivityTheory.ThKG.Loc.ConeFacA := (PositivityTheory.ThKG.Loc.Cone.coneFac_all h_GlobalTheory_ThK_ActsEx h_GlobalTheory_ThK_StabEx h_Weil6_ThKF_ArchOp h_Weil6_ThKF_ArchUniq h_Weil6_Mix_PureSt h_Weil6_ThKG_Loc_Cone_ArchCone h_Weil6_ThKG_Loc_Cone_VacFixX).2.1
  have h_Weil6_ThKG_Loc_StdA : PositivityTheory.ThKG.Loc.StdA := (PositivityTheory.ThKG.Std.stdA)
  have h_Weil6_ThKG_LocA_ : PositivityTheory.ThKG.LocA' := (PositivityTheory.ThKG.Loc.locA_of h_Weil6_ThKG_Loc_Hyp h_Weil6_ThKG_Loc_Hyp2 h_Weil6_ThKG_Loc_ConeFacA h_Weil6_ThKG_Loc_StdA)
  have h_Weil6_ThKG_Loc_ConeFacB : PositivityTheory.ThKG.Loc.ConeFacB := (PositivityTheory.ThKG.Loc.Cone.coneFac_all h_GlobalTheory_ThK_ActsEx h_GlobalTheory_ThK_StabEx h_Weil6_ThKF_ArchOp h_Weil6_ThKF_ArchUniq h_Weil6_Mix_PureSt h_Weil6_ThKG_Loc_Cone_ArchCone h_Weil6_ThKG_Loc_Cone_VacFixX).2.2
  have h_Weil6_ThKG_Loc_StdB : PositivityTheory.ThKG.Loc.StdB := (PositivityTheory.ThKG.Std.stdB)
  have h_Weil6_ThKG_LocB_ : PositivityTheory.ThKG.LocB' := (PositivityTheory.ThKG.Loc.locB_of h_Weil6_ThKG_Loc_Hyp h_Weil6_ThKG_Loc_Hyp2 h_Weil6_ThKG_Loc_ConeFacB h_Weil6_ThKG_Loc_StdB)
  have h_GlobalTheory_ThK_EndA : GlobalTheory.ThK.EndA := (PositivityTheory.Sph.Tr.endAB_sph hSiegelSet h_Weil6_ThKG_Tow_WeilEx hKCo hFinRam hFinSplit hFinInert h_GlobalTheory_RealLift_LieSecond h_Weil6_ThKF_ArchLie h_GlobalTheory_ThK_Dbl_SiegelWeilStd h_GlobalTheory_ThK_Dbl_EisBL).1
  have h_Weil6_ThKG_EndA_ : PositivityTheory.ThKG.EndA' := (PositivityTheory.ThKG.endA'_of h_GlobalTheory_ThK_EndA)
  have h_GlobalTheory_ThK_EndB : GlobalTheory.ThK.EndB := (PositivityTheory.Sph.Tr.endAB_sph hSiegelSet h_Weil6_ThKG_Tow_WeilEx hKCo hFinRam hFinSplit hFinInert h_GlobalTheory_RealLift_LieSecond h_Weil6_ThKF_ArchLie h_GlobalTheory_ThK_Dbl_SiegelWeilStd h_GlobalTheory_ThK_Dbl_EisBL).2
  have h_Weil6_ThKG_EndB_ : PositivityTheory.ThKG.EndB' := (PositivityTheory.ThKG.endB'_of h_GlobalTheory_ThK_EndB)
  have h_Weil6_ThKG_Leaves : PositivityTheory.ThKG.Leaves := ⟨h_GlobalTheory_ThK_EvZero, h_GlobalTheory_ThK_EvCone, h_GlobalTheory_ThK_StabEx, h_GlobalTheory_ThK_TowerA, h_GlobalTheory_ThK_TowerB, h_GlobalTheory_ThK_FacNe, h_GlobalTheory_ThK_MatchEx, h_Weil6_ThKG_LeviEx, h_Weil6_ThKG_PolDense, h_GlobalTheory_ThK_WeilConv, h_GlobalTheory_ThK_SoCont, h_GlobalTheory_ThK_SplitEx, h_GlobalTheory_ThK_CTBigZero, h_GlobalTheory_ThK_CTSmallZero, h_GlobalTheory_ThK_CTBigCone, h_GlobalTheory_ThK_CTSmallCone, h_GlobalTheory_ThK_AnAll, h_GlobalTheory_ThK_PolRe, h_GlobalTheory_ThK_NonZeroAn, h_GlobalTheory_ThK_PolZero, h_Weil6_ThKG_LocA_, h_Weil6_ThKG_LocB_, h_Weil6_ThKG_EndA_, h_Weil6_ThKG_EndB_, h_GlobalTheory_ThK_KReal, h_GlobalTheory_ThK_KFin⟩
  exact PositivityTheory.ThKG.agree_of_leaves h_Weil6_ThKG_Leaves h_GlobalTheory_ThK_KDecay h_GlobalTheory_ThK_KCoinv
end PositivityTheory.Sph.Tr

-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.OrbitAvg.avg_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T19:36:55.962455+00:00
-- url     : https://prove2.me/submissions/68dce589-41e3-4872-a153-fbfff2244139

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_45.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_SlashAddSmulPow
import Definitions.hex_29.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashUnnormalizedConstMul
import Definitions.hex_ea.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertHolomorphicUnnormalizedSlashOfPos
import Definitions.hex_53.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertModerateGrowthUnnormalizedSlash
import Definitions.hex_47.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashRationalMatrixProperties
import Definitions.hex_a8.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSeedOrbitFiniteAndCongruence
import Definitions.hex_39.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertQExpPadicCongruencePowPrimePow
import Definitions.hex_4e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertQExpPadicBoundAlgebraProperties
import Definitions.hex_26.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsOrbitAverageOfSeedPowersWeight
import Theorems.hex_16.hex_51.Thm_GlobalTheory_HilbertThetaSeries_OrbitAvg_sl_sum
import Theorems.hex_50.hex_b4.Thm_GlobalTheory_HilbertThetaSeries_OrbitAvg_det_free_slash_finset_sum
import Theorems.hex_92.hex_50.Thm_GlobalTheory_HilbertThetaSeries_OrbitAvg_hol_pow
import Theorems.hex_25.hex_e4.Thm_GlobalTheory_HilbertThetaSeries_OrbitAvg_hol_sum
import Theorems.hex_0d.hex_77.Thm_GlobalTheory_HilbertThetaSeries_OrbitAvg_gr_pow
import Theorems.hex_0d.hex_ff.Thm_GlobalTheory_HilbertThetaSeries_OrbitAvg_gr_sum
import Theorems.hex_23.hex_16.Thm_GlobalTheory_HilbertThetaSeries_OrbitAvg_small_sum
import Theorems.hex_9d.hex_30.Thm_GlobalTheory_HilbertThetaSeries_OrbitAvg_norm_natCast_inv_le
import Theorems.hex_bd.hex_1b.Thm_GlobalTheory_HilbertThetaSeries_OrbitAvg_sl_cancel
import Theorems.hex_23.hex_dc.Thm_CCRuleCW_main
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_18.hex_d0.Thm_Formalism_CyclotomicNorms_PermutationFixedPoints_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_f1.hex_ac.Thm_Formalism_ELL_CubeTwoAlt_main
import Theorems.hex_5f.hex_6e.Thm_Formalism_ELL_Lemma2Aux_main
import Theorems.hex_2f.hex_4d.Thm_Formalism_FG_CoefficientBoundsFormalGroupWitt_main
import Theorems.hex_01.hex_32.Thm_Formalism_FG_FunctionalEquationHom_main
import Theorems.hex_57.hex_87.Thm_Formalism_FG_HeightVAux_main
import Theorems.hex_75.hex_6d.Thm_Formalism_FG_InjVAux_main
import Theorems.hex_d2.hex_e0.Thm_Formalism_FG_InvIntVAux_main
import Theorems.hex_fa.hex_ff.Thm_Formalism_FG_KeyVAux_main
import Theorems.hex_95.hex_11.Thm_Formalism_FG_ShiftFEAux_main
import Theorems.hex_3b.hex_42.Thm_Formalism_FourierDecayAlt_P_A6x7_Hess_main
import Theorems.hex_1c.hex_2f.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_main
import Theorems.hex_08.hex_11.Thm_Formalism_FourierDecayAlt_P_A6x7_Osc_main
import Theorems.hex_0c.hex_46.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_main
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_06.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_main
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_b1.hex_bf.Thm_Formalism_FourierDecayAlt_Q_RttLevelZero_main
import Theorems.hex_54.hex_00.Thm_Formalism_FourierDecayAlt_Q_TPresMain_sl_sum
import Theorems.hex_d7.hex_70.Thm_Formalism_G0_LengthLayersP_main
import Theorems.hex_93.hex_1f.Thm_Formalism_G0_TopsWeightFunctionBounds_main
import Theorems.hex_81.hex_d6.Thm_Formalism_G0_WalkSharpP_main
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_5b.hex_41.Thm_Formalism_GM_M_PhiIntegrality_norm_natCast_inv_le
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_b2.hex_44.Thm_Formalism_L2_GlobalTheoryTheory_Comp_Coord_main
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_be.hex_bf.Thm_Formalism_LT_FrobP_main
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_24.hex_4a.Thm_Formalism_MainNotions_IntegralHeckeForms_card_ne_zero
import Theorems.hex_16.hex_5c.Thm_Formalism_MainNotions_LatticeVariant_Pack_main
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_a0.hex_75.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_main
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_bc.hex_75.Thm_Formalism_MainNotions_PlaneGram_Slope_congr
import Theorems.hex_ad.hex_d6.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_congr
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_6b.hex_e2.Thm_GlobalTheory_AbelianPartLift_main
import Theorems.hex_c2.hex_4d.Thm_GlobalTheory_AdaptedBasis_main
import Theorems.hex_7e.hex_8f.Thm_GlobalTheory_AddClosure_main
import Theorems.hex_71.hex_84.Thm_GlobalTheory_AddCoeff_main
import Theorems.hex_1a.hex_34.Thm_GlobalTheory_AddEig_main
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_d6.Thm_GlobalTheory_AdditiveBiext_main
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_e3.Thm_GlobalTheory_AnalyticLineDerivative_main
import Theorems.hex_7a.hex_26.Thm_GlobalTheory_ArcLieCompare_main
import Theorems.hex_0d.hex_a9.Thm_GlobalTheory_BXOf_main
import Theorems.hex_82.hex_00.Thm_GlobalTheory_Balanced_main
import Theorems.hex_fe.hex_46.Thm_GlobalTheory_BaseExpansionExists_main
import Theorems.hex_78.hex_0d.Thm_GlobalTheory_BetaAdd_main
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_BiextTriv_main
import Theorems.hex_fc.hex_78.Thm_GlobalTheory_BilinCalc_main
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_95.hex_8f.Thm_GlobalTheory_BoxFamScalar_main
import Theorems.hex_2c.hex_fb.Thm_GlobalTheory_CMGeneratorSquareModuli_main
import Theorems.hex_fa.hex_c8.Thm_GlobalTheory_CMGeneratorSquare_main
import Theorems.hex_8b.hex_94.Thm_GlobalTheory_CMVal_IdealIdele_main
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_a7.hex_42.Thm_GlobalTheory_ChartCmp_FrameRatio_main
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_67.hex_15.Thm_GlobalTheory_ClosedPol_main
import Theorems.hex_84.hex_39.Thm_GlobalTheory_CompRat_Acts_main
import Theorems.hex_12.hex_e3.Thm_GlobalTheory_CompleteBaseExpansion_main
import Theorems.hex_ab.hex_bc.Thm_GlobalTheory_ConstLie_main
import Theorems.hex_85.hex_1b.Thm_GlobalTheory_ConstTanFormal_main
import Theorems.hex_ec.hex_19.Thm_GlobalTheory_ConstTanRed_main
import Theorems.hex_9d.hex_cf.Thm_GlobalTheory_ConvOfProd_main
import Theorems.hex_b6.hex_d9.Thm_GlobalTheory_CubNondeg_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_d2.hex_c4.Thm_GlobalTheory_CuspFormEvaluationComplement_main
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_a9.hex_91.Thm_GlobalTheory_CutTrivIne_main
import Theorems.hex_d4.hex_97.Thm_GlobalTheory_Cut_ShaBound_main
import Theorems.hex_08.hex_b3.Thm_GlobalTheory_DenseFibreIso_main
import Theorems.hex_a7.hex_64.Thm_GlobalTheory_DeterminantSimpLemma_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_a5.hex_80.Thm_GlobalTheory_DiscUniformisation_main
import Theorems.hex_6a.hex_f9.Thm_GlobalTheory_DiscrJacGlobal_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_ae.hex_8d.Thm_GlobalTheory_EigTie_IsEigSys_congr
import Theorems.hex_1b.hex_8f.Thm_GlobalTheory_EighthPower_main
import Theorems.hex_32.hex_b9.Thm_GlobalTheory_EpsAct_main
import Theorems.hex_e8.hex_a3.Thm_GlobalTheory_EquivDesc_main
import Theorems.hex_ba.hex_06.Thm_GlobalTheory_Ex_AbPartIso_main
import Theorems.hex_ef.hex_ed.Thm_GlobalTheory_Ex_ActPt_main
import Theorems.hex_43.hex_66.Thm_GlobalTheory_Ex_AdicNormSum_main
import Theorems.hex_1b.hex_6c.Thm_GlobalTheory_Ex_IntVal_main
import Theorems.hex_14.hex_f7.Thm_GlobalTheory_Ex_OneGen_main
import Theorems.hex_56.hex_1e.Thm_GlobalTheory_Ex_PrimitiveExpansion_main
import Theorems.hex_16.hex_ae.Thm_GlobalTheory_ExactTerm_main
import Theorems.hex_51.hex_7f.Thm_GlobalTheory_ExpInt_main
import Theorems.hex_8d.hex_f6.Thm_GlobalTheory_ExportFromInputs_card_ne_zero
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_FamBaseChange_main
import Theorems.hex_05.hex_4f.Thm_GlobalTheory_FamDimension_main
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_e1.hex_7c.Thm_GlobalTheory_FiniteBirationalNear_main
import Theorems.hex_3d.hex_c6.Thm_GlobalTheory_FiniteDVRValuation_main
import Theorems.hex_56.hex_c4.Thm_GlobalTheory_FiniteFieldCountEstimate_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_fa.hex_f3.Thm_GlobalTheory_FiniteImage_main
import Theorems.hex_29.hex_b5.Thm_GlobalTheory_FiniteOnePoint_main
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_49.hex_55.Thm_GlobalTheory_FormalExt_main
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_FramedForms_main
import Theorems.hex_0a.hex_16.Thm_GlobalTheory_FullExtend_main
import Theorems.hex_71.hex_fc.Thm_GlobalTheory_GBasis_main
import Theorems.hex_dd.hex_3e.Thm_GlobalTheory_GLq_HcRing_main
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_GLq_LabelModel_pos
import Theorems.hex_bf.hex_20.Thm_GlobalTheory_GLq_ResCuspProd_main
import Theorems.hex_fd.hex_3e.Thm_GlobalTheory_GaugeAdjoint_main
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_89.hex_ef.Thm_GlobalTheory_GenericExt_main
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_20.hex_80.Thm_GlobalTheory_GoodReductionUnif_main
import Theorems.hex_b5.hex_1c.Thm_GlobalTheory_HCComm_main
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_cd.hex_e2.Thm_GlobalTheory_HilbertThetaSeries_Growth_gr_sl
import Theorems.hex_4a.hex_d3.Thm_GlobalTheory_HilbertThetaSeries_Growth_gr_smul
import Theorems.hex_ed.hex_97.Thm_GlobalTheory_HilbertThetaSeries_HolKeep_main
import Theorems.hex_24.hex_d5.Thm_GlobalTheory_HilbertThetaSeries_RatSlash_rat_slash
import Theorems.hex_fc.hex_0d.Thm_GlobalTheory_HilbertThetaSeries_SlashCocycle_slash_cocycle
import Theorems.hex_9c.hex_1b.Thm_GlobalTheory_HilbertThetaSeries_slash_add_smul_pow
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_5a.hex_1d.Thm_GlobalTheory_IntSeries_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_f8.hex_74.Thm_GlobalTheory_IntegralCombination_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_67.hex_0d.Thm_GlobalTheory_IotaInj_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_df.hex_ae.Thm_GlobalTheory_IsoLimitIdeal_main
import Theorems.hex_04.hex_91.Thm_GlobalTheory_IsoLimit_main
import Theorems.hex_72.hex_57.Thm_GlobalTheory_IsolatedTheoremFour_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_ac.hex_dc.Thm_GlobalTheory_KS_InvField_main
import Theorems.hex_4b.hex_7e.Thm_GlobalTheory_KS_ProdLift_main
import Theorems.hex_51.hex_7c.Thm_GlobalTheory_KS_SquareField_main
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_45.hex_16.Thm_GlobalTheory_KeyIota_main
import Theorems.hex_76.hex_5a.Thm_GlobalTheory_KeyNear_main
import Theorems.hex_f8.hex_74.Thm_GlobalTheory_KeyOnPol_main
import Theorems.hex_25.hex_97.Thm_GlobalTheory_KeyRow_main
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_8a.hex_08.Thm_GlobalTheory_KosResidueExact_main
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_52.hex_09.Thm_GlobalTheory_LabelsAgree_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_47.hex_5a.Thm_GlobalTheory_LevelVanishing_main
import Theorems.hex_fa.hex_a2.Thm_GlobalTheory_LiftTest_main
import Theorems.hex_ca.hex_12.Thm_GlobalTheory_LocM_Per_Rel_congr
import Theorems.hex_f0.hex_c3.Thm_GlobalTheory_LocTriv_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_0d.hex_2e.Thm_GlobalTheory_LocalSaturation_main
import Theorems.hex_24.hex_71.Thm_GlobalTheory_LocalWeightUnits_main
import Theorems.hex_49.hex_c9.Thm_GlobalTheory_LowerTriangularMul_main
import Theorems.hex_e9.hex_8a.Thm_GlobalTheory_MatchTerm_main
import Theorems.hex_18.hex_aa.Thm_GlobalTheory_MatrixEntryBound_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_98.hex_34.Thm_GlobalTheory_Mem_Top_ExportAt_congr
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_a1.hex_1c.Thm_GlobalTheory_MulSupp_main
import Theorems.hex_66.hex_38.Thm_GlobalTheory_NatMulIntegerMultiple_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_e3.hex_c1.Thm_GlobalTheory_NatMulMem_main
import Theorems.hex_30.hex_64.Thm_GlobalTheory_NearFibreIso_main
import Theorems.hex_1c.hex_83.Thm_GlobalTheory_NewPrime_UnivCocycle_main
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_NilpotentLift_main
import Theorems.hex_2f.hex_a2.Thm_GlobalTheory_NonzeroClosedFibre_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_a7.hex_1b.Thm_GlobalTheory_NormValuation_main
import Theorems.hex_c1.hex_3d.Thm_GlobalTheory_NotLeSqSup_main
import Theorems.hex_9e.hex_4e.Thm_GlobalTheory_NullExp_main
import Theorems.hex_fb.hex_9c.Thm_GlobalTheory_OneBasis_AdaptedFamily_main
import Theorems.hex_91.hex_4f.Thm_GlobalTheory_OneBasis_Calc_main
import Theorems.hex_4b.hex_69.Thm_GlobalTheory_OneBasis_ModelBasis_main
import Theorems.hex_2a.hex_0b.Thm_GlobalTheory_OneBasis_UnifLoc_main
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_df.hex_3c.Thm_GlobalTheory_PELOfUnif_main
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_7a.hex_06.Thm_GlobalTheory_PhiValue_main
import Theorems.hex_a6.hex_2e.Thm_GlobalTheory_PointLawsEdge_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_b7.hex_7c.Thm_GlobalTheory_PowKernel_main
import Theorems.hex_97.hex_53.Thm_GlobalTheory_PowMap_main
import Theorems.hex_29.hex_03.Thm_GlobalTheory_PowerPullback_main
import Theorems.hex_d5.hex_30.Thm_GlobalTheory_PowerTangent_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_ea.hex_59.Thm_GlobalTheory_Proof_level_eq_parahoric_category_main
import Theorems.hex_d0.hex_03.Thm_GlobalTheory_PsiCoordLocal_main
import Theorems.hex_58.hex_9b.Thm_GlobalTheory_PsiQuadratic_main
import Theorems.hex_49.hex_ed.Thm_GlobalTheory_PsiScalUnit_main
import Theorems.hex_28.hex_7d.Thm_GlobalTheory_PsiWZeroProd_main
import Theorems.hex_f7.hex_2e.Thm_GlobalTheory_PsiZero_main
import Theorems.hex_0f.hex_60.Thm_GlobalTheory_PullGenG_main
import Theorems.hex_de.hex_3a.Thm_GlobalTheory_PullInt_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_ee.hex_d8.Thm_GlobalTheory_PullbackValuation_main
import Theorems.hex_2d.hex_ea.Thm_GlobalTheory_QBox_main
import Theorems.hex_a6.hex_e9.Thm_GlobalTheory_QPow_main
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_bb.hex_ef.Thm_GlobalTheory_QuasiAffineTorus_main
import Theorems.hex_66.hex_0a.Thm_GlobalTheory_RatioVal_main
import Theorems.hex_b7.hex_a9.Thm_GlobalTheory_RationalIntegralCoordinates_main
import Theorems.hex_de.hex_b9.Thm_GlobalTheory_RayZeta_IsRayL_congr
import Theorems.hex_bc.hex_cc.Thm_GlobalTheory_RedTotal_main
import Theorems.hex_4b.hex_86.Thm_GlobalTheory_RelBasisFibre_main
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_da.hex_28.Thm_GlobalTheory_SS_Dil_gr_sum
import Theorems.hex_2b.hex_87.Thm_GlobalTheory_SS_OrdTwist_main
import Theorems.hex_93.hex_d8.Thm_GlobalTheory_SatLin_main
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_a9.hex_69.Thm_GlobalTheory_SecSpread_main
import Theorems.hex_8f.hex_58.Thm_GlobalTheory_SectionsDescent_main
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_SectionsProduct_main
import Theorems.hex_34.hex_c2.Thm_GlobalTheory_SemiAbelianDescent_main
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_02.hex_bb.Thm_GlobalTheory_SimilarTranspose_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_84.hex_80.Thm_GlobalTheory_SmoothLimit_main
import Theorems.hex_be.hex_a1.Thm_GlobalTheory_SmoothNilLift_main
import Theorems.hex_bf.hex_e7.Thm_GlobalTheory_SpanMulInertiaEigenvalues_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_32.hex_2e.Thm_GlobalTheory_SplitChartsField_main
import Theorems.hex_62.hex_95.Thm_GlobalTheory_SpreadLevel_main
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_ef.hex_3d.Thm_GlobalTheory_SymLin_main
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_fb.hex_b1.Thm_GlobalTheory_T_hilbertQExp_padicBound_algebra_properties
import Theorems.hex_13.hex_03.Thm_GlobalTheory_T_hilbertQExp_padicCongruence_pow_prime_pow
import Theorems.hex_10.hex_67.Thm_GlobalTheory_T_hilbert_seed_orbit_finite_and_congruence
import Theorems.hex_8f.hex_b3.Thm_GlobalTheory_TateTop_Gen_congr
import Theorems.hex_81.hex_53.Thm_GlobalTheory_TauValues_main
import Theorems.hex_fc.hex_f6.Thm_GlobalTheory_TestValuation_main
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_1b.hex_3d.Thm_GlobalTheory_ThetaEigen_main
import Theorems.hex_aa.hex_5e.Thm_GlobalTheory_ThetaIrred_main
import Theorems.hex_31.hex_39.Thm_GlobalTheory_ThetaLin_main
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_81.hex_e8.Thm_GlobalTheory_TorusLift_main
import Theorems.hex_8e.hex_34.Thm_GlobalTheory_TorusModel_main
import Theorems.hex_05.hex_fd.Thm_GlobalTheory_TorusQuotLift_main
import Theorems.hex_f0.hex_20.Thm_GlobalTheory_TorusQuotientGlue_main
import Theorems.hex_35.hex_15.Thm_GlobalTheory_TrueGeo_ExtConj_main
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_9c.hex_e6.Thm_GlobalTheory_TwoPrimeSection_main
import Theorems.hex_1a.hex_89.Thm_GlobalTheory_UT_AdicValSum_main
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_UT_CoefVal_main
import Theorems.hex_4d.hex_d6.Thm_GlobalTheory_UT_EndBaseChange_main
import Theorems.hex_49.hex_5a.Thm_GlobalTheory_UT_EndTors_main
import Theorems.hex_c4.hex_95.Thm_GlobalTheory_UT_OLinEnd_main
import Theorems.hex_b9.hex_51.Thm_GlobalTheory_UT_OLinTors_main
import Theorems.hex_b8.hex_89.Thm_GlobalTheory_UT_PhiOrder_main
import Theorems.hex_1b.hex_35.Thm_GlobalTheory_UT_PrimPull_main
import Theorems.hex_1b.hex_db.Thm_GlobalTheory_UT_ProdConv_main
import Theorems.hex_1a.hex_e6.Thm_GlobalTheory_UT_PullDescent_main
import Theorems.hex_03.hex_71.Thm_GlobalTheory_UT_PullExp_main
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_b5.hex_e8.Thm_GlobalTheory_UT_SmallPoint_main
import Theorems.hex_f3.hex_7e.Thm_GlobalTheory_UT_SmallZero_main
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_b4.hex_1a.Thm_GlobalTheory_UT_SymFrame_main
import Theorems.hex_e8.hex_92.Thm_GlobalTheory_UT_ThetaConstVal_main
import Theorems.hex_d8.hex_5c.Thm_GlobalTheory_UT_TxVal_main
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_b7.hex_66.Thm_GlobalTheory_UU_BoxSec_main
import Theorems.hex_57.hex_f1.Thm_GlobalTheory_UU_Eqv_main
import Theorems.hex_dd.hex_34.Thm_GlobalTheory_UU_ExpExt_main
import Theorems.hex_5c.hex_f9.Thm_GlobalTheory_UU_ExpFUniq_main
import Theorems.hex_ca.hex_e3.Thm_GlobalTheory_UU_FESection_main
import Theorems.hex_93.hex_43.Thm_GlobalTheory_UU_IntGen_main
import Theorems.hex_0b.hex_e5.Thm_GlobalTheory_UU_PointImage_main
import Theorems.hex_76.hex_92.Thm_GlobalTheory_UU_RedAdd_main
import Theorems.hex_f6.hex_37.Thm_GlobalTheory_UU_RedOnto_main
import Theorems.hex_e0.hex_e2.Thm_GlobalTheory_UU_SchurConst_main
import Theorems.hex_87.hex_e1.Thm_GlobalTheory_UU_TorPtEx_main
import Theorems.hex_9d.hex_2b.Thm_GlobalTheory_UU_Transl_main
import Theorems.hex_3b.hex_f0.Thm_GlobalTheory_UU_Weight_main
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_UltrametricPowerBound_main
import Theorems.hex_b1.hex_96.Thm_GlobalTheory_UnRep_StdInhab_main
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_UnimodularLatticeLemma_main
import Theorems.hex_4f.hex_35.Thm_GlobalTheory_UnitBallFree_main
import Theorems.hex_6d.hex_3a.Thm_GlobalTheory_UnitBallVal_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_ValuedPrincipal_main
import Theorems.hex_2a.hex_48.Thm_GlobalTheory_WeightTwo_main
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_bc.hex_d3.Thm_GlobalTheory_ZH_LabelKernel_main
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_ZH_PsiForm_main
import Theorems.hex_8c.hex_f2.Thm_GlobalTheory_ZH_SeriesAtPoint_main
import Theorems.hex_81.hex_d9.Thm_GlobalTheory_ZH_SeriesProd_main
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_ZH_Shift_main
import Theorems.hex_be.hex_75.Thm_GlobalTheory_ZH_TestVal_main
import Theorems.hex_9a.hex_9c.Thm_GlobalTheory_ZH_TorusVal_main
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fc.hex_34.Thm_GlobalTheory_ZH_ValLat_main
import Theorems.hex_65.hex_6f.Thm_GlobalTheory_ZH_WeightBound_main
import Theorems.hex_90.hex_9f.Thm_GlobalTheory_ZH_WeightZeroUnit_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_10.hex_13.Thm_PI_CMT_main
import Theorems.hex_4a.hex_7d.Thm_PI_HJP_main
import Theorems.hex_41.hex_5e.Thm_PI_IntAdCpctOpenWork_main
import Theorems.hex_4c.hex_01.Thm_PI_LatMinWork_main
import Theorems.hex_00.hex_f7.Thm_PI_LocGlobInclWork_main
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_7d.hex_88.Thm_PI_SplitIntLoc_Proof_main
import Theorems.hex_e7.hex_ab.Thm_PI_TrDualLocW_main
import Theorems.hex_9e.hex_0e.Thm_PI_UnitaryCorollaryDerivatives_CRH_main
import Theorems.hex_8a.hex_6c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_main
import Theorems.hex_a2.hex_7f.Thm_PI_UnitaryGroupMassFormula_BesselLevi_main
import Theorems.hex_0b.hex_16.Thm_PI_UnitaryGroupMassFormula_FlagGramNonneg_main
import Theorems.hex_42.hex_9a.Thm_PI_UnitaryGroupMassFormula_HassePresH_main
import Theorems.hex_8e.hex_64.Thm_PI_WeylForKWork_DimensionInduction_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_6e.hex_90.Thm_UpperTheory_Reformulated_B_ExistsCoprimeMulDvdPow_main
import Theorems.hex_e9.hex_47.Thm_UpperTheory_Reformulated_B_LinearTermOfSubstitution_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main
import Theorems.hex_5f.hex_32.Thm_UpperTheory_V_TR_CuspSub_HasSat_card
import Theorems.hex_f5.hex_36.Thm_UpperTheory_V_TR_CuspSub_IsLocComp_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.OrbitAvg
namespace GlobalTheory.HilbertThetaSeries.OrbitAvg
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime] (ι : Qbar p ≃+* ℂ), p ≠ 2 → ∀ δ : F, IsDel p δ → ∀ θ : Hn F → ℂ, Seed ι δ θ → ∀ y : (Af F)ˣ, AtP p δ y → ∃ N : ℕ, ∀ M : ℕ, p ^ N ∣ M → ∃ f : Hn F → ℂ, Comp ι δ ((p - 1) * M) (aff y 0) f := by
  intro F _ _ _ p _ ι hp2 δ hδ θ hθ y hy
  classical
  obtain ⟨hfin, hone, h1, hgrp⟩ := GlobalTheory.T.hilbert_seed_orbit_finite_and_congruence F p ι hp2 δ hδ θ hθ y hy
  set g0 := aff y (0 : Af F) with hg0
  set T := hfin.toFinset with hT
  have hmem : ∀ g, g ∈ T ↔ ∃ γ, Stab g0 γ ∧ g = sl (p - 1) (toInf γ) θ := fun g => by
    rw [hT, Set.Finite.mem_toFinset]; rfl
  have hpos : ∀ γ, Stab g0 γ → Pos (toInf γ) := fun γ hγ => ((GlobalTheory.HilbertThetaSeries.RatSlash.rat_slash F 0 θ).2.1 γ).1.2 hγ.1
  have hθT : sl (p - 1) (toInf 1) θ ∈ T := (hmem _).2 ⟨1, h1, rfl⟩
  have hTne : T.Nonempty := ⟨_, hθT⟩
  have hcard : (T.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hTne)

  have hmap : ∀ γ, Stab g0 γ → ∀ g ∈ T, sl (p - 1) (toInf γ) g ∈ T := by
    intro γ hγ g hg
    obtain ⟨γ', hγ', rfl⟩ := (hmem g).1 hg
    refine (hmem _).2 ⟨γ' * γ, (hgrp γ' γ hγ' hγ).1, ?_⟩
    rw [map_mul, (SlashCocycle.slash_cocycle F (p - 1) _ _ θ (hpos γ' hγ') (hpos γ hγ)).2.2.2.1]
  have hperm : ∀ γ, Stab g0 γ → ∀ M : ℕ, ∑ g ∈ T, (sl (p - 1) (toInf γ) g) ^ M = ∑ g ∈ T, g ^ M := by
    intro γ hγ M
    have hγi := (hgrp γ γ hγ hγ).2
    refine Finset.sum_nbij' (fun g => sl (p - 1) (toInf γ) g) (fun g => sl (p - 1) (toInf γ⁻¹) g)
      (fun g hg => hmap γ hγ g hg) (fun g hg => hmap γ⁻¹ hγi g hg) (fun g _ => ?_) (fun g _ => ?_) (fun g _ => rfl)
    · exact sl_cancel _ _ _ (hpos γ hγ) (hpos _ hγi) (by rw [← map_mul, mul_inv_cancel, map_one]) g
    · exact sl_cancel _ _ _ (hpos _ hγi) (hpos γ hγ) (by rw [← map_mul, inv_mul_cancel, map_one]) g
  have hholT : ∀ g ∈ T, Hol g := by
    intro g hg
    obtain ⟨γ, hγ, rfl⟩ := (hmem g).1 hg
    exact (HolKeep.main F (p - 1) θ θ 0 hθ.hol hθ.hol).2.2.2.2.2 _ (hpos γ hγ) |>.2
  have hgrT : ∀ g ∈ T, Gr g := by
    intro g hg
    obtain ⟨γ, hγ, rfl⟩ := (hmem g).1 hg
    exact Growth.gr_sl _ _ hθ.gr
  refine ⟨T.card.factorization p, ?_⟩
  rintro M ⟨m, rfl⟩
  set c : ℂ := (T.card : ℂ)⁻¹ with hc
  refine ⟨c • ∑ g ∈ T, g ^ (p ^ T.card.factorization p * m), ?_, ?_, ?_, ?_⟩
  · exact (HolKeep.main F 0 _ θ c
      (hol_sum T (fun g => g ^ (p ^ T.card.factorization p * m)) fun g hg => hol_pow (hholT g hg) _) hθ.hol).2.1
  · exact Growth.gr_smul c (gr_sum T (fun g => g ^ (p ^ T.card.factorization p * m)) fun g hg => gr_pow (hgrT g hg) _)
  · intro γ hγ
    have L := fun (f : Hn F → ℂ) => GlobalTheory.HilbertThetaSeries.slash_add_smul_pow F (p - 1) (p ^ T.card.factorization p * m) (toInf γ) f f c
    rw [(GlobalTheory.HilbertThetaSeries.slash_add_smul_pow F _ 0 (toInf γ) _ θ c).2.2.2.2.1, sl_sum]
    congr 1
    rw [← hperm γ hγ]
    exact Finset.sum_congr rfl fun g _ => (L g).2.2.2.2.2
  · intro γ hγ
    set N := T.card.factorization p
    have L := fun (f : Hn F → ℂ) => GlobalTheory.HilbertThetaSeries.slash_add_smul_pow F (p - 1) (p ^ N * m) (toInf γ) f f c
    have e : sl0 ((p - 1) * (p ^ N * m)) (toInf γ) (c • ∑ g ∈ T, g ^ (p ^ N * m)) - 1 =
        c • ∑ g ∈ T, ((sl0 (p - 1) (toInf γ) g) ^ (p ^ N * m) - 1) := by
      rw [(GlobalTheory.HilbertThetaSeries.slash_add_smul_pow F _ 0 (toInf γ) _ θ c).2.1, det_free_slash_finset_sum, Finset.sum_congr rfl fun g _ => (L g).2.2.1, Finset.sum_sub_distrib, smul_sub,
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hc, inv_mul_cancel₀ hcard, one_smul]
    rw [e]
    have hS : Small ι ((p : ℝ)⁻¹ ^ (N + 1)) (∑ g ∈ T, ((sl0 (p - 1) (toInf γ) g) ^ (p ^ N * m) - 1)) := by
      refine small_sum ι T _ hTne fun g hg => ?_
      obtain ⟨γ', hγ', rfl⟩ := (hmem g).1 hg
      exact GlobalTheory.T.hilbertQExp_padicCongruence_pow_prime_pow F p ι _ (hone γ' hγ' γ hγ) N m
    have H := (GlobalTheory.T.hilbertQExp_padicBound_algebra_properties F p ι _ _ _ _ c hS hS).2.2.1
    have hθ1 := hone 1 h1 γ hγ
    refine (GlobalTheory.T.hilbertQExp_padicBound_algebra_properties F p ι _ _ _ _ c H hθ1).2.2.2.1 ?_
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hn : ‖ι.symm c‖ ≤ (p : ℝ) ^ N := by
      rw [hc, map_inv₀, map_natCast]
      exact norm_natCast_inv_le p T.card (Finset.card_ne_zero.2 hTne)
    calc ‖ι.symm c‖ * (p : ℝ)⁻¹ ^ (N + 1) ≤ (p : ℝ) ^ N * (p : ℝ)⁻¹ ^ (N + 1) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = (p : ℝ)⁻¹ := by rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp0.ne', one_pow, one_mul]
end GlobalTheory.HilbertThetaSeries.OrbitAvg

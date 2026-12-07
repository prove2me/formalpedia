-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.ArchEq.Crit.volume_chart_crit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:32:57.471167+00:00
-- url     : https://prove2.me/submissions/543a9bea-4132-4c6b-8b8d-775a82bddab1

import Mathlib
import Definitions.hex_53.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatiosEqOfSameOrbit
import Definitions.hex_8b.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCyclePointDictionaryStatement
import Definitions.hex_10.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexPointLiftsToMulticoneStatement
import Definitions.hex_25.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointsEqIffSameTorusOrbitStatement
import Definitions.hex_4a.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnderOfSameOrbitStatement
import Definitions.hex_f0.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DehomogenizedEvalEqRatioStatement
import Definitions.hex_77.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsSheetOnlyNull
import Definitions.hex_33.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCriticalFibreInfinite
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_b1.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BadProjectionLocusNull
import Theorems.hex_bb.hex_87.Thm_GlobalTheory_CompanionTheory_MixZ_ArchEq_Crit_exists_injective
import Theorems.hex_78.hex_fc.Thm_GlobalTheory_CompanionTheory_MixZ_ArchEq_Crit_exists_proj_ne_zero
import Theorems.hex_7b.hex_6e.Thm_GlobalTheory_CompanionTheory_MixZ_ArchEq_Crit_exists_lift
import Theorems.hex_78.hex_c0.Thm_GlobalTheory_CompanionTheory_MixZ_ArchEq_Crit_over_liftOf
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_76.hex_63.Thm_GlobalTheory_CompanionTheory_MixZ_ArchEq_ratios_eq_of_sameOrbit
import Theorems.hex_cb.hex_d3.Thm_GlobalTheory_CompanionTheory_MixZ_ArchEq_segre_orbit
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_88.hex_96.Thm_GlobalTheory_FinChart_measurePreserving_toV
import Theorems.hex_f7.hex_68.Thm_GlobalTheory_SCV_analyticOnNhd_iff_differentiableOn
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_22.hex_ec.Thm_GlobalTheory_T_mixed_cycle_point_dictionary
import Theorems.hex_b8.hex_a6.Thm_GlobalTheory_T_points_eq_iff_same_torus_orbit
import Theorems.hex_5f.hex_e8.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_Allowed_mono
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_8d.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_AddBlockBridge_proof_0f55500440ab
import Theorems.hex_0e.hex_62.Thm_P2M_GroundTheory_Heights__Heights_AffineChartTrdeg_proof_d2fd3db9293e
import Theorems.hex_5d.hex_72.Thm_P2M_GroundTheory_Heights__Heights_BlockImage_proof_c9ac903e5a49
import Theorems.hex_47.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_BlockSurjectivity_proof_ed86d47a4688
import Theorems.hex_0e.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_BoundedMonomials_proof_7c784f48e4b3
import Theorems.hex_68.hex_02.Thm_P2M_GroundTheory_Heights__Heights_ChartCrossRatio_proof_6ef80343ab6c
import Theorems.hex_ec.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_ChartDenominatorAlt_proof_5da06b6208a9
import Theorems.hex_b0.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_ChartFormsAlt_proof_20f45a120250
import Theorems.hex_c6.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_ChartLatNmSection_proof_21d0e7e6fb98
import Theorems.hex_ad.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_ChartLatSection_proof_a1a554adc1f2
import Theorems.hex_e6.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChartMetric_proof_7fe3e6ffea8d
import Theorems.hex_a9.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_ChartPrimality_proof_d40fadf0cfb9
import Theorems.hex_53.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_ChartRingDescription_proof_2ced52265063
import Theorems.hex_18.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_ChartVanishing_proof_d8577fbfa970
import Theorems.hex_a5.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_proof_0e59d74b380d
import Theorems.hex_8a.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExists_proof_9f7a68bbdf98
import Theorems.hex_a6.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_proof_0a9ffdd46c66
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e
import Theorems.hex_92.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_proof_3c289e5b675c
import Theorems.hex_df.hex_71.Thm_P2M_GroundTheory_Heights__Heights_ConeDimOfChowForm_proof_4902a506838c
import Theorems.hex_a8.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_ConePointsConverse_proof_7beb38a4e1e1
import Theorems.hex_6b.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_ConePoints_proof_cf6adf4458b3
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_09.hex_18.Thm_P2M_GroundTheory_Heights__Heights_CriticalFibreInfinite_proof_85acac545b44
import Theorems.hex_e3.hex_55.Thm_P2M_GroundTheory_Heights__Heights_DualBasisExists_proof_77e67ff47494
import Theorems.hex_c8.hex_52.Thm_P2M_GroundTheory_Heights__Heights_ExtensionDimension_proof_eaf511157b59
import Theorems.hex_90.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_proof_bfbcefa7fcd9
import Theorems.hex_e6.hex_da.Thm_P2M_GroundTheory_Heights__Heights_FibreCompDimZ_proof_65597af90fd0
import Theorems.hex_71.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FibrePoints_proof_790197ee5e1c
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_cf.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_proof_e9bfb864d7e9
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
import Theorems.hex_84.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_proof_788f8a1a83b2
import Theorems.hex_b0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_proof_e0340555c578
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_25.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_proof_4a0254b94345
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_proof_430964d65828
import Theorems.hex_fc.hex_48.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_proof_bc085c65b8cd
import Theorems.hex_76.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_proof_2cb040962af2
import Theorems.hex_ce.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_proof_ecf8ad090624
import Theorems.hex_38.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_proof_059e7dc472f4
import Theorems.hex_92.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_proof_a61ca187712b
import Theorems.hex_c5.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_proof_7031e1a11260
import Theorems.hex_f8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_proof_70e6ef43d2f0
import Theorems.hex_b6.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_proof_a93d885aebf6
import Theorems.hex_a2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_proof_c5f44b3a0cb0
import Theorems.hex_ec.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_proof_3f3db06eb8f6
import Theorems.hex_a8.hex_46.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_proof_7c9b0279ef2d
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_99.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_proof_8e68944cb141
import Theorems.hex_1e.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_proof_ad209974f87b
import Theorems.hex_1d.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_proof_878b39cc99c3
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_0a.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_proof_75a7cbad319e
import Theorems.hex_2d.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_proof_50f5ecdcc75d
import Theorems.hex_eb.hex_07.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_proof_0a47e7848016
import Theorems.hex_04.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_proof_175cae7f6f64
import Theorems.hex_a9.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_proof_9b289c5f4e63
import Theorems.hex_e9.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_proof_3fe709757bc3
import Theorems.hex_e6.hex_77.Thm_P2M_GroundTheory_Heights__Heights_GeometricArithmeticNumbers_proof_38982a8fd0ce
import Theorems.hex_5d.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_HadamardGramBound_proof_e888534874b1
import Theorems.hex_b0.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HeightAsIntersection_proof_9d47be4786fd
import Theorems.hex_d6.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HomogGeneratorsExist_proof_a5c999dabf98
import Theorems.hex_65.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_IdealIndexPlaces_proof_dfec9ab124c3
import Theorems.hex_9e.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_ImplicitCurve_proof_a85e02a226ac
import Theorems.hex_99.hex_82.Thm_P2M_GroundTheory_Heights__Heights_IncIdealBelow_proof_347cc2a95877
import Theorems.hex_c2.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IncIdealDim_proof_c6937941cb1e
import Theorems.hex_3a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_proof_d634d984bcca
import Theorems.hex_41.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_proof_e4472f073e25
import Theorems.hex_09.hex_47.Thm_P2M_GroundTheory_Heights__Heights_IncidenceZeroLocus_proof_d2bcebd65e98
import Theorems.hex_9e.hex_25.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_LineDegreeBundle_proof_c3395fbafb47
import Theorems.hex_23.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_HolomorphicFibreInfinite_proof_2a14330f99ea
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_a1.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_LatticeLineExists_proof_e05e923cf719
import Theorems.hex_17.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_LatticePacking_proof_d694c453e837
import Theorems.hex_32.hex_27.Thm_P2M_GroundTheory_Heights__Heights_LatticePointCount_proof_b7aa27ceaf98
import Theorems.hex_09.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_proof_3ec1c6b761f0
import Theorems.hex_a4.hex_30.Thm_P2M_GroundTheory_Heights__Heights_LineIdealDual_proof_47ff3c513dc1
import Theorems.hex_1d.hex_24.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_proof_bf27ffa11a53
import Theorems.hex_1b.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_MonomialMapNorm_proof_092e0f3b512a
import Theorems.hex_40.hex_88.Thm_P2M_GroundTheory_Heights__Heights_MonomialMap_proof_bbfb667d17d0
import Theorems.hex_07.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AssociatedMultiHomogPrime_proof_749a219c930b
import Theorems.hex_57.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_proof_5bce0e875870
import Theorems.hex_f2.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ColonMultiHomog_proof_89514dc80a8c
import Theorems.hex_9c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumberLE_proof_387d54420c16
import Theorems.hex_26.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumber_proof_6bf074de633c
import Theorems.hex_79.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByForm_proof_b44260dcf444
import Theorems.hex_54.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutPieces_proof_0d2ae38a67a0
import Theorems.hex_12.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTClosure_proof_64088810f424
import Theorems.hex_13.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTEventuallyConst_proof_42eb709a2798
import Theorems.hex_1d.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTOfUnitSteps_proof_41122ca94b7b
import Theorems.hex_f9.hex_17.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DiffStepExpansion_proof_58c438165979
import Theorems.hex_e8.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimStrictDrop_proof_15777780f510
import Theorems.hex_09.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EventualValueFacts_proof_11bc4474d04d
import Theorems.hex_11.hex_72.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_proof_9860939069fd
import Theorems.hex_cb.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepLength_proof_86d6f2aa590e
import Theorems.hex_88.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericCycleCorresp_proof_721ec022f47c
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericPieceRank_proof_7cb93377162e
import Theorems.hex_ad.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceFree_proof_1de8e556616d
import Theorems.hex_8f.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceQuot_proof_ce5357543371
import Theorems.hex_a3.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbDegBound_proof_217df29a6fd6
import Theorems.hex_79.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnCut_proof_a651fe2909d2
import Theorems.hex_51.hex_47.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnVanishBlock_proof_30f55825ab61
import Theorems.hex_5e.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAssoc_proof_dc97b3a45d1b
import Theorems.hex_5e.hex_88.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumOfFiltration_proof_3beeaac7352f
import Theorems.hex_88.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumPoint_proof_19b16af12153
import Theorems.hex_a3.hex_99.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumVanish_proof_7f139f099c8c
import Theorems.hex_ca.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MixedDiffLinear_proof_c8fa9d60a210
import Theorems.hex_41.hex_40.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_proof_af70a5a37a53
import Theorems.hex_62.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeCriterion_proof_5052a3ab7930
import Theorems.hex_21.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrimeFiltration_proof_b2d01b14f6ac
import Theorems.hex_c6.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RelevantDimGe_proof_edf5b5ec95d4
import Theorems.hex_94.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialCycleEval_proof_017382fa96cd
import Theorems.hex_23.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialDimBound_proof_548075edbce9
import Theorems.hex_27.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_proof_bd738eb41ba7
import Theorems.hex_77.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealMultiHomog_proof_41306882bd1b
import Theorems.hex_79.hex_79.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealSurj_proof_5a2bf0b15861
import Theorems.hex_32.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialMultAt_proof_48501fc8ffc0
import Theorems.hex_70.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialPieceRank_proof_72f9ec9b0a7a
import Theorems.hex_07.hex_32.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TopDimMinimal_proof_02dfc18e0d04
import Theorems.hex_09.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_OneBlockModel_proof_dbba04e4af05
import Theorems.hex_02.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_OneBlockPoints_proof_635331ed52de
import Theorems.hex_1b.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_OneBlockStandard_proof_86583f6dbece
import Theorems.hex_a5.hex_64.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_proof_d5922d801c8e
import Theorems.hex_b1.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_PlurisubharmonicMetric_proof_de6730ae6bdf
import Theorems.hex_64.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_PointHeightDegree_proof_7e9af8e52ee3
import Theorems.hex_93.hex_91.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_proof_e8c42df3799a
import Theorems.hex_e3.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_differentiableAt_proj_segre_36c3e8284232
import Theorems.hex_bb.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_differentiableAt_ratio_f91644499ea4
import Theorems.hex_9d.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_exists_injective_67792887b40a
import Theorems.hex_4b.hex_02.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_exists_proj_ne_zero_40f19f1ce188
import Theorems.hex_d8.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_proof_ca1c1cb4046c
import Theorems.hex_2a.hex_67.Thm_P2M_GroundTheory_Heights__Heights_ReadsMul_proof_58b9d991dba4
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4
import Theorems.hex_5c.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_SectionCycle_proof_3828a064ad7c
import Theorems.hex_21.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_SectionInjectivity_proof_6840946bc339
import Theorems.hex_8b.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_SectionNorm_proof_feadc2837ee9
import Theorems.hex_60.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_SectionOrder_proof_bddbab880594
import Theorems.hex_f4.hex_49.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_proof_2216872fd496
import Theorems.hex_23.hex_31.Thm_P2M_GroundTheory_Heights__Heights_SheetOnlyNull_analyticOnNhd_det_jacC_ddf5e32b96d3
import Theorems.hex_1b.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_SheetOnlyNull_injective_iff_det_ne_zero_4dda9d931b27
import Theorems.hex_ea.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_SheetOnlyNull_proof_03186e126e60
import Theorems.hex_a3.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_SmallSections_proof_c35f9e518aa3
import Theorems.hex_8a.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_SpanningAtDominantWeight_proof_b383ce6a628c
import Theorems.hex_c8.hex_19.Thm_P2M_GroundTheory_Heights__Heights_SupNormEquality_proof_85d812e34c8f
import Theorems.hex_d1.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartDomain_proof_21ce6d6c2573
import Theorems.hex_78.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartTorsion_proof_5ea1ab7636cd
import Theorems.hex_80.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowNormFormGeneric_proof_fa4fec175ea3
import Theorems.hex_69.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowNormForm_proof_f6470eb724c4
import Theorems.hex_b3.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowSecDegree_proof_68e50720dc8e
import Theorems.hex_43.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowSecDvd_proof_c26640242149
import Theorems.hex_26.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Vertical_CodimOnePrimeAvoid_proof_831a604c3c86
import Theorems.hex_cc.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreClosedComponent_proof_f184af0dda16
import Theorems.hex_ba.hex_60.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCompDim_proof_408f77c658d7
import Theorems.hex_32.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCut_proof_03cffe778f86
import Theorems.hex_02.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FiniteOrd_proof_116ce7704fa7
import Theorems.hex_5d.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GaussDVR_proof_7cec4fb464b7
import Theorems.hex_9c.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GaussEq_proof_40345398bcfa
import Theorems.hex_f4.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenChowIrreducible_proof_c7ec941a8f81
import Theorems.hex_f8.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecDomain_proof_c1a222b85f9e
import Theorems.hex_e9.hex_60.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecKer_proof_655d92c77234
import Theorems.hex_23.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecSeparable_proof_6e94edb29636
import Theorems.hex_c3.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenericFibreDrop_proof_17e85410d2f3
import Theorems.hex_21.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_IncidenceNull_proof_16442ed8c79d
import Theorems.hex_f8.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_LengthDecomp_proof_ad84518a0f0a
import Theorems.hex_0d.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Vertical_Main_proof_672bfefe9f51
import Theorems.hex_92.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormDvd_proof_fe9f2267a875
import Theorems.hex_1b.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormEval_proof_90bb5aef2d2d
import Theorems.hex_3c.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormIrreducible_proof_dc3d921e3e2c
import Theorems.hex_4e.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormLocalization_proof_32fc6cd719d5
import Theorems.hex_be.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormIdentity_proof_a9df3967635c
import Theorems.hex_83.hex_80.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormLength_proof_f28ebae2fbe8
import Theorems.hex_5f.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_OrdEq_proof_dc4e6a51d451
import Theorems.hex_c9.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParAlgIndep_proof_e1c5efead5be
import Theorems.hex_0e.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParDVRIsDVR_proof_89ccb0a7b1eb
import Theorems.hex_9a.hex_95.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParFracIsFractionRing_proof_ca1b5eb77810
import Theorems.hex_ce.hex_02.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveScale_proof_a7a57f4f44d3
import Theorems.hex_4f.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveUnit_proof_387162804e13
import Theorems.hex_73.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ResidueAlgIndep_proof_508eb810a7fa
import Theorems.hex_34.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFieldChange_proof_8385afe2af7e
import Theorems.hex_7b.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgField_proof_730301ea002c
import Theorems.hex_a3.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFinite_proof_274e432fb2b0
import Theorems.hex_c8.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBFinite_proof_7dd2ab686244
import Theorems.hex_d4.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBGeneric_proof_871bb7272d80
import Theorems.hex_fe.hex_12.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBLinInj_proof_7e8f3cf8cc60
import Theorems.hex_ed.hex_19.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBTorsionFree_proof_5499ef21601c
import Theorems.hex_c1.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecIdealOfPrime_proof_7b1f67fe69a9
import Theorems.hex_08.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecLinNZD_proof_78ad207adbde
import Theorems.hex_d0.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecCompDim_proof_172508824a98
import Theorems.hex_43.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecFirstNeField_proof_780325c50d42
import Theorems.hex_3e.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecLength_proof_5a3f61a13b5b
import Theorems.hex_fb.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecMax_proof_cbb06f69eb13
import Theorems.hex_da.hex_62.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecResidue_proof_62605cd37d88
import Theorems.hex_67.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertSpec_proof_5605baf82bc9
import Theorems.hex_ba.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertTermEq_proof_84fc7ba4561c
import Theorems.hex_8d.hex_80.Thm_P2M_GroundTheory_Heights__Heights_WeightedDegree_proof_85eb495056d9
import Theorems.hex_c4.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_YPlusArithVar_proof_8dcae79f5f9d
import Theorems.hex_cd.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_YPlusMetric_proof_7c82270e8502
import Theorems.hex_b3.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_YPlusSec_proof_31d80310769a
import Theorems.hex_0b.hex_05.Thm_P2M_GroundTheory_Heights__Heights_YPlusSmall_proof_e4400d312741
import Theorems.hex_fd.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_YPlusSupSmall_proof_81abc59a4dca
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_41.hex_70.Thm_ReciprocityTheory_AnForm_A_det_jacC
import Theorems.hex_2a.hex_93.Thm_ReciprocityTheory_AnForm_volume_eq_zero_of_locally_in_analytic_zero_set
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_fibreFinite
import Theorems.hex_21.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_of_sameOrbit
import Theorems.hex_08.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_sameOrbit_of_segre
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.Points GlobalTheory.ChartGlue
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit segre fibre IsGoodProj IsSheet HermLine IsSmoothHerm sheetDensity maDensity ptsIntegral ptsIntegralAt pot)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn logNormRat)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.ArchEq GlobalTheory.CompanionTheory.MixZ.ArchEq.Crit
open Filter Topology
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.PtsSheetOnlyNull
open ReciprocityTheory.ChartRestriction.G.Geo (MRing fibreFinite sameOrbit_of_segre mem_mcPts_of_sameOrbit)
namespace GlobalTheory.CompanionTheory.MixZ.ArchEq.Crit
theorem _root_.solution : ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (X : Scheme.{0}) [IsIntegral X] (i : X ⟶ MP ℤ m n) [IsClosedImmersion i] (D : ℕ),
    GlobalTheory.IsArithVar (i ≫ mpStr ℤ m n) D → ∀ Ψ : GlobalTheory.CompanionTheory.MixZ.ArchEq.LinProj n D,
      IsGoodProj (ptIdeal (i (genericPoint X))) Ψ → ∀ c : GlobalTheory.AlgChart (i ≫ mpStr ℤ m n) σ₀ D,
        volume (c.e.target ∩ c.e.symm ⁻¹' {y | (∃ z, GlobalTheory.CompanionTheory.MixZ.ArchEq.Over i y z ∧ Ψ (segre z) 0 = 0) ∨
          ¬ GlobalTheory.CompanionTheory.MixZ.ArchEq.IsRegAt i Ψ c y}) = 0 := by
  intro m n X _ i _ D hX Ψ hΨ c
  obtain ⟨-, hp₃, hp₄, -⟩ := GlobalTheory.T.mixed_cycle_point_dictionary m n X i (D + 1) hX.dim_eq
  have hP := hp₄ (hp₃.2 hX.charZero)
  have hPh := hP.2.1.2.1
  have hCF := CriticalFibreInfinite.proof
  have horb : ∀ (O : Set (Fin D → ℂ)) (γ : (Fin D → ℂ) → (Σ k, Bk n k) → ℂ), O ⊆ c.finChart.target →
      (∀ v ∈ O, Over i (c.finChart.symm v) (γ v)) → ∀ v ∈ O, ∀ v' ∈ O, SameOrbit (γ v) (γ v') → v = v' := by
    intro O γ hO hγ v hv v' hv' h
    have e := (GlobalTheory.T.points_eq_iff_same_torus_orbit m n X i _ _ _ _ (hγ v hv) (hγ v' hv')).2 h
    calc v = c.finChart (c.finChart.symm v) := (c.finChart.right_inv (hO hv)).symm
      _ = c.finChart (c.finChart.symm v') := congrArg _ e
      _ = v' := c.finChart.right_inv (hO hv')
  have hlift : ∀ v ∈ c.finChart.target, ∃ (O : Set (Fin D → ℂ)) (γ : (Fin D → ℂ) → (Σ k, Bk n k) → ℂ), IsOpen O ∧
      v ∈ O ∧ O ⊆ c.finChart.target ∧ DifferentiableOn ℂ γ O ∧
      ∀ v ∈ O, Over i (c.finChart.symm v) (γ v) ∧ γ v ∈ mcPts (ptIdeal (i (genericPoint X))) := by
    intro v hvT
    obtain ⟨O, γ, hOo, hvO, hOT, hγd, hγ⟩ := exists_lift (y := c.finChart.symm v) hPh c
    refine ⟨O, γ, hOo, ?_, hOT, hγd, hγ⟩
    have := hvO (c.finChart.map_target hvT)
    rwa [c.finChart.right_inv hvT] at this
  have hS1 : volume {v | v ∈ c.finChart.target ∧ ∃ z, Over i (c.finChart.symm v) z ∧ Ψ (segre z) 0 = 0} = 0 := by
    apply ReciprocityTheory.AnForm.volume_eq_zero_of_locally_in_analytic_zero_set
    rintro v ⟨hvT, -⟩
    obtain ⟨O, γ, hOo, hvO, hOT, hγd, hγ⟩ := hlift v hvT
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hOo v hvO
    have hdiff : ∀ w ∈ O, DifferentiableAt ℂ γ w := fun w hw => (hγd w hw).differentiableAt (hOo.mem_nhds hw)
    refine ⟨Metric.ball v r, Metric.isOpen_ball, Metric.mem_ball_self hr, (convex_ball v r).isPreconnected,
      fun w => Ψ (segre (γ w)) 0, ?_, ?_, ?_⟩
    · have hd : DifferentiableOn ℂ (fun w => Ψ (segre (γ w)) 0) O := fun w hw =>
        (differentiableAt_pi.1 (differentiableAt_proj_segre Ψ (hdiff w hw)) 0).differentiableWithinAt
      exact ((SCV.analyticOnNhd_iff_differentiableOn hOo).2 hd).mono hball
    · exact exists_proj_ne_zero hCF hP hΨ Metric.isOpen_ball
        (fun w hw => ⟨hdiff w (hball hw), (hγ w (hball hw)).2⟩)
        (fun a ha b hb => horb O γ hOT (fun u hu => (hγ u hu).1) a (hball ha) b (hball hb))
        (Metric.mem_ball_self hr)
    · rintro w ⟨⟨-, z', hz', h0'⟩, hw⟩
      obtain ⟨a, ha, e⟩ := (GlobalTheory.T.points_eq_iff_same_torus_orbit m n X i _ _ _ _ hz' (hγ w (hball hw)).1).1 rfl
      rw [segre_orbit e, map_smul, Pi.smul_apply, smul_eq_mul] at h0'
      exact (mul_eq_zero.1 h0').resolve_left (Finset.prod_ne_zero_iff.2 fun k _ => ha k)
  have hS2 : volume {v | v ∈ c.finChart.target ∧ (∀ z, Over i (c.finChart.symm v) z → Ψ (segre z) 0 ≠ 0) ∧
      ¬ IsRegAt i Ψ c (c.finChart.symm v)} = 0 := by
    apply ReciprocityTheory.AnForm.volume_eq_zero_of_locally_in_analytic_zero_set
    rintro v ⟨hvT, hnz, -⟩
    obtain ⟨O, γ, hOo, hvO, hOT, hγd, hγ⟩ := hlift v hvT
    have hdiff : ∀ w ∈ O, DifferentiableAt ℂ γ w := fun w hw => (hγd w hw).differentiableAt (hOo.mem_nhds hw)
    have hcont : ContinuousOn (fun w => Ψ (segre (γ w)) 0) O := fun w hw =>
      (differentiableAt_pi.1 (differentiableAt_proj_segre Ψ (hdiff w hw)) 0).continuousAt.continuousWithinAt
    have hO'o : IsOpen (O ∩ (fun w => Ψ (segre (γ w)) 0) ⁻¹' {0}ᶜ) :=
      hcont.isOpen_inter_preimage hOo isOpen_compl_singleton
    have hτd : DifferentiableOn ℂ (fun w => PtsSheetOnlyNull.ratio (Ψ (segre (γ w))))
        (O ∩ (fun w => Ψ (segre (γ w)) 0) ⁻¹' {0}ᶜ) := fun w hw =>
      (differentiableAt_ratio Ψ (hdiff w hw.1) hw.2).differentiableWithinAt
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO'o v ⟨hvO, hnz _ (hγ v hvO).1⟩
    refine ⟨Metric.ball v r, Metric.isOpen_ball, Metric.mem_ball_self hr, (convex_ball v r).isPreconnected,
      fun w => (ReciprocityTheory.AnForm.A.jacC (fun w => PtsSheetOnlyNull.ratio (Ψ (segre (γ w)))) w).det,
      (SheetOnlyNull.analyticOnNhd_det_jacC hO'o hτd).mono hball, ?_, ?_⟩
    · obtain ⟨y1, hy1, hinj⟩ := exists_injective hCF hP hΨ Metric.isOpen_ball ⟨v, Metric.mem_ball_self hr⟩
        (fun w hw => ⟨hdiff w (hball hw).1, (hγ w (hball hw).1).2⟩)
        (fun a ha b hb => horb O γ hOT (fun u hu => (hγ u hu).1) a (hball ha).1 b (hball hb).1)
        (fun w hw => (hball hw).2)
      refine ⟨y1, hy1, ?_⟩
      show (ReciprocityTheory.AnForm.A.jacC _ y1).det ≠ 0
      rw [ReciprocityTheory.AnForm.A.det_jacC]
      exact (SheetOnlyNull.injective_iff_det_ne_zero _).1 hinj
    · rintro w ⟨⟨hwT, -, hnr⟩, hw⟩
      show (ReciprocityTheory.AnForm.A.jacC _ w).det = 0
      rw [ReciprocityTheory.AnForm.A.det_jacC]
      have hev : projCoord i Ψ ∘ c.finChart.symm =ᶠ[𝓝 w]
          fun w => PtsSheetOnlyNull.ratio (Ψ (segre (γ w))) := by
        filter_upwards [hO'o.mem_nhds (hball hw)] with u hu
        have hso := (GlobalTheory.T.points_eq_iff_same_torus_orbit m n X i _ _ _ _ (over_liftOf (hγ u hu.1).1) (hγ u hu.1).1).1 rfl
        exact ratios_eq_of_sameOrbit Ψ hso hu.2
      unfold IsRegAt at hnr
      rw [not_not, c.finChart.right_inv hwT, hev.fderiv_eq] at hnr
      exact hnr
  have key : volume (c.finChart.target ∩ c.finChart.symm ⁻¹' {y | (∃ z, Over i y z ∧ Ψ (segre z) 0 = 0) ∨
      ¬ IsRegAt i Ψ c y}) = 0 := by
    refine measure_mono_null ?_ (measure_union_null hS1 hS2)
    rintro v ⟨hvT, hvB⟩
    by_cases h : ∃ z, Over i (c.finChart.symm v) z ∧ Ψ (segre z) 0 = 0
    · exact Or.inl ⟨hvT, h⟩
    · exact Or.inr ⟨hvT, fun z hz h0 => h ⟨z, hz, h0⟩, hvB.resolve_left h⟩
  rw [← (GlobalTheory.FinChart.measurePreserving_toV (D := D)).measure_preimage_emb
    (GlobalTheory.FinChart.toV D).toHomeomorph.measurableEmbedding]
  exact key
end GlobalTheory.CompanionTheory.MixZ.ArchEq.Crit

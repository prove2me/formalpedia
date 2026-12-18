-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Top.TestRest.finite_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T02:37:09.461886+00:00
-- url     : https://prove2.me/submissions/bff08a88-5523-41b2-8c6c-ecb21d1fbb6c

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_51.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_RestAt
import Definitions.hex_c1.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreePowerSumMulZeroStatement
import Definitions.hex_11.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RemainderTermSummableStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_dc.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialRemainderBound
import Theorems.hex_8b.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_Sg_mul
import Theorems.hex_95.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_Sg_trans
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_flagI_rl
import Theorems.hex_b3.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_psumAt_eq
import Theorems.hex_ab.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_isFlag
import Theorems.hex_ba.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_lie_eq
import Theorems.hex_ac.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_mu_eq
import Theorems.hex_10.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_fib_sg
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ff.hex_c6.Thm_GlobalTheory_T_test_polynomial_shift_total
import Theorems.hex_8a.hex_36.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CharacterAtIdentity_full_e903cee18eeb
import Theorems.hex_fa.hex_15.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CharacterBound_full_be9e9a8adaf4
import Theorems.hex_76.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_ChebyshevThetaBound_full_74f2b475e0c6
import Theorems.hex_ad.hex_21.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvAboveTop_full_bbf36404d2ce
import Theorems.hex_6b.hex_10.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvAtTop_full_69ba501a12c4
import Theorems.hex_de.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvIdealComponent_full_19f27b5eed3e
import Theorems.hex_33.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvIdealRepresentation_full_bc54837b1b9a
import Theorems.hex_9e.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvMonomialReduction_full_945b7de3d413
import Theorems.hex_e0.hex_84.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvPolynomialReduction_full_7eda83e57639
import Theorems.hex_48.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvStaircaseComponent_full_9e8e9da78022
import Theorems.hex_84.hex_01.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvStaircaseDegree_full_1c78be412b03
import Theorems.hex_cc.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvStepReduction_full_8458af5557e7
import Theorems.hex_c6.hex_74.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvariantTopDegree_full_e62d65b13225
import Theorems.hex_a6.hex_70.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombCardYoungCells_full_a2deb8bdcff0
import Theorems.hex_b4.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombCellOfWordInj_full_12d4cde37c79
import Theorems.hex_c7.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombCellOfWordMem_full_238d88853157
import Theorems.hex_1a.hex_26.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombCellOfWordMono_full_a73495519064
import Theorems.hex_05.hex_50.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombCfAtStair_full_40eb07f6834a
import Theorems.hex_6a.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombCfBound_full_121d7a6b9ab8
import Theorems.hex_8f.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombCfMonomialPsumOne_full_af2df44ead16
import Theorems.hex_fb.hex_57.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombCfUpdateZero_full_e0a3397cce39
import Theorems.hex_35.hex_de.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombCfVandermondePsumOne_full_acee8f792858
import Theorems.hex_a2.hex_27.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombDetDescFactorial_full_976509fad25e
import Theorems.hex_96.hex_69.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombExtendWord_full_7450b51e7274
import Theorems.hex_13.hex_98.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombHookBranch_full_dfa743f64290
import Theorems.hex_a0.hex_71.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombHookCount_full_32b308803a2a
import Theorems.hex_e9.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombHookShapeFacts_full_bc5a4e8ede3e
import Theorems.hex_25.hex_47.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombPcntAppend_full_acc05e03b2d1
import Theorems.hex_f7.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombSortLe_full_a64e47add82b
import Theorems.hex_a3.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombSortShiftDistinct_full_a5ede8622bf0
import Theorems.hex_1e.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombSortShift_full_47e8f0edc244
import Theorems.hex_79.hex_92.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombStripSum_full_d851cf699e27
import Theorems.hex_a8.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombTableEqWords_full_3e3924a87954
import Theorems.hex_9a.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombTableauOfWord_full_f2e7dc495617
import Theorems.hex_51.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombTableauRowCount_full_389dbc5494f8
import Theorems.hex_47.hex_47.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombTableauRowLattice_full_a0c208ada94d
import Theorems.hex_3a.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombTableauRowPrefix_full_54dd6639ed97
import Theorems.hex_fc.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombVandermondeSucc_full_1d0685289076
import Theorems.hex_42.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombWordOfTableau_full_f5653fa5d38e
import Theorems.hex_02.hex_19.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CombYoungRowCard_full_c813030776d2
import Theorems.hex_27.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_DividedDifferenceOfVandermonde_full_6a7bba678ae1
import Theorems.hex_6c.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_ExponentialTail_full_7a0567091f4c
import Theorems.hex_ea.hex_18.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FibreTranslationInvariance_full_9cb5e0a9578d
import Theorems.hex_2c.hex_47.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagAltCoeffInjective_full_cc62cf5fa985
import Theorems.hex_f7.hex_49.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagAltTopDegree_full_7dffe21212ac
import Theorems.hex_03.hex_74.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagAntisymDecomposition_full_baf412d09596
import Theorems.hex_bc.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagAntisymHomogeneous_full_089e4ab9c507
import Theorems.hex_7b.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagCoeffBlockPermute_full_1b1a8aacc8bf
import Theorems.hex_23.hex_32.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagDiffNotDvd_full_0109b3929383
import Theorems.hex_a4.hex_17.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagDiffPrime_full_483ce2b20547
import Theorems.hex_7f.hex_40.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagDividedDifferencePoly_full_405487d546a0
import Theorems.hex_ad.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagHomogeneousComponentMul_full_1627970eb9f9
import Theorems.hex_49.hex_63.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagInjSumBound_full_5dfc98da8de3
import Theorems.hex_82.hex_30.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagIntegralAntisymmetrize_full_eeb20d730b30
import Theorems.hex_28.hex_31.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagIntegralKillsPowerSums_full_6d71b6c7de66
import Theorems.hex_4b.hex_17.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagIntegralPermute_full_910439be4ca4
import Theorems.hex_a3.hex_75.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagIntegralTopComponent_full_9cbb77a6346c
import Theorems.hex_b5.hex_de.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagIntegralTopDegree_full_8d16ef97eeb9
import Theorems.hex_5f.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagIntegralVandermondeMul_full_531c027ba1bb
import Theorems.hex_9a.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagIntegralVandermondePos_full_523af4e5fbe1
import Theorems.hex_a7.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagIntegralViaQuotient_full_8c89c17f3e8d
import Theorems.hex_2f.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagPowerSumPreimage_full_acc35912f746
import Theorems.hex_ec.hex_01.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagPowerSumSymmetric_full_0d8df09f55dd
import Theorems.hex_cc.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagProdPrimesDvd_full_906ec5e784f7
import Theorems.hex_da.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagQuotientHomogeneous_full_72cadfa0e78a
import Theorems.hex_7c.hex_97.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagRestrictConstantCoeff_full_56c0db0390cb
import Theorems.hex_24.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagRestrictDecomposition_full_81445b3f2073
import Theorems.hex_d0.hex_af.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagRestrictHomogeneous_full_a38e8ad60116
import Theorems.hex_6c.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagRestrictPowerSum_full_ba24f1cee647
import Theorems.hex_51.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagRestrictSymmetric_full_1bf5886415b0
import Theorems.hex_69.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagStaircaseOrbit_full_325970eefb47
import Theorems.hex_c4.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagSwapDivisible_full_d34074075fcd
import Theorems.hex_66.hex_60.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagSymmetricMulAntisym_full_d6ffdc792abc
import Theorems.hex_2a.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagVandermondeDvd_full_0d1503408a8a
import Theorems.hex_b8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagVandermondeHomogeneous_full_b2195938cb5c
import Theorems.hex_fb.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FrobeniusCharacterFormula_full_d57cb132c1c2
import Theorems.hex_4d.hex_06.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FrobeniusDimensionFormula_full_dce8aa991133
import Theorems.hex_43.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_GeometricTail_full_3c7fd1248857
import Theorems.hex_a2.hex_48.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_HomogeneousComponentMul_full_3a8601b4db8c
import Theorems.hex_cf.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_HookCharacterSumIdentity_full_245810daeaa0
import Theorems.hex_8c.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_HookDimensionSum_full_2c56bb197724
import Theorems.hex_7c.hex_02.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_HookSumBound_full_78466f7d6a46
import Theorems.hex_ec.hex_51.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_HookTableauCount_full_5361d7e54478
import Theorems.hex_bf.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_IntegerLogSquareTail_full_8714f3ca6313
import Theorems.hex_07.hex_43.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_IntegralIsDividedDifference_full_92f90ea3fcaf
import Theorems.hex_13.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_LemmaA_full_925a84f1de40
import Theorems.hex_df.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_LemmaB_full_71334f1ae190
import Theorems.hex_a9.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_LemmaC_full_a1a3c3fbd384
import Theorems.hex_94.hex_da.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_LinearTermValue_full_762a9ab4b28c
import Theorems.hex_1b.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_OtherFactorBound_full_3d79b5ad6449
import Theorems.hex_61.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_OtherFactorFormula_full_cf0e2a1ed7c0
import Theorems.hex_a1.hex_84.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_PlueckerCauchyBinet_full_07398753b1a1
import Theorems.hex_bd.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_PlueckerHadamard_full_3a52413067c0
import Theorems.hex_8c.hex_98.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_PrimeLogSquareTail_full_ceb67cf33cd9
import Theorems.hex_b2.hex_13.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestBoundOfPrimeBound_full_76a880978aa9
import Theorems.hex_ba.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestBound_full_9b54a3883cda
import Theorems.hex_e7.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestBound_imp_418d1793129e
import Theorems.hex_a7.hex_67.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestConstants_full_75cd308195a0
import Theorems.hex_21.hex_92.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestInnerTsumBound_full_c13806118edf
import Theorems.hex_8e.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestKSumBound_full_1bb140916656
import Theorems.hex_ce.hex_53.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestPolynomialDecomposes_full_55ff70f3dc28
import Theorems.hex_d4.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestPolynomialHomogeneousDecomposition_full_25f2dcfac2f1
import Theorems.hex_4e.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestPolynomialHomogeneous_full_4ed68b347d39
import Theorems.hex_6f.hex_85.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestPrimeBoundOfFactor_full_c23d395211e5
import Theorems.hex_27.hex_79.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestPrimeBound_full_84e1adbde3f2
import Theorems.hex_b2.hex_55.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestTermWellDefined_full_9b36c427a781
import Theorems.hex_fb.hex_70.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SameFactorBound_full_32bf6e325320
import Theorems.hex_10.hex_51.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SameFactorFormula_full_0e624987fd47
import Theorems.hex_21.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchAevalSignedRename_full_79ef64126dc5
import Theorems.hex_97.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchAltPartitionExpansion_full_e28c28589258
import Theorems.hex_7a.hex_45.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchAlternantHomogeneous_full_6ca67f6e8826
import Theorems.hex_bd.hex_59.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchAlternantRenamePlace_full_40ebdb78f8d5
import Theorems.hex_f2.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchAntisymmetrizePlace_full_e8bcbb290184
import Theorems.hex_42.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchBlockVandermondeOne_full_b17d90d47421
import Theorems.hex_23.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchCompleteAtRootsOfUnity_full_01872a23f2e5
import Theorems.hex_4c.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchCompleteGenerating_full_b051b4f42243
import Theorems.hex_68.hex_53.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchConcatAlternantZero_full_e42cdf7347bb
import Theorems.hex_46.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchConcatAlternant_full_1fd7a1ca9c82
import Theorems.hex_74.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchConcatExponent_full_b7c4fb33c9d4
import Theorems.hex_05.hex_82.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchEvalPowerSumHom_full_c78e3131bb56
import Theorems.hex_e8.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchHookResidues_full_cf607ced4155
import Theorems.hex_df.hex_af.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchJTMatrixDetAtRoots_full_7d9431260bf1
import Theorems.hex_56.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchNonHookResidues_full_a34acf2e4b73
import Theorems.hex_9e.hex_45.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchPowerSumAtRootsOfUnity_full_3fd1fd930c4c
import Theorems.hex_e8.hex_67.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchPowerSumHomWeighted_full_11a273df002a
import Theorems.hex_cf.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchProdOneSubRootsOfUnity_full_0766884ec754
import Theorems.hex_2b.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchResidueCount_full_f9c6158eaffa
import Theorems.hex_81.hex_20.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchRootOfUnityBialternant_full_abe2801d1258
import Theorems.hex_4b.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchRootOfUnityRowsEq_full_94353e573b5c
import Theorems.hex_f8.hex_44.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchRootOfUnityRowsPerm_full_39935a2b6559
import Theorems.hex_86.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchRootOfUnityVandermondeNe_full_af13e13f16b7
import Theorems.hex_a2.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchSchurAtRootsOfUnity_full_3fc58ddee4ff
import Theorems.hex_0f.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchSchurEvalMatrix_full_39823c23b1d4
import Theorems.hex_ff.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchSchurHomogeneous_full_d2b01cbe5f9c
import Theorems.hex_46.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchSchurRowsToK_full_6807e5702aa2
import Theorems.hex_e7.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchSmallBlockProduct_full_c3bc156ba57e
import Theorems.hex_19.hex_80.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchStrictAntiSplit_full_cd2c8a7f34b8
import Theorems.hex_b0.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchWeightedPreimage_full_c6ac76d8e174
import Theorems.hex_13.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchurPowerSumCoefficient_full_fadeb4af4c7a
import Theorems.hex_24.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchurSignCoefficient_full_b07fe1049dc1
import Theorems.hex_7a.hex_41.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_ShiftSumRule_full_7a58391d2cd2
import Theorems.hex_0f.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_ShiftTotalValues_full_7f3805352155
import Theorems.hex_fe.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SmallRankBound_full_d150789134bf
import Theorems.hex_bc.hex_72.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SmallRankWeakHypothesis_full_dd8bcb8f130e
import Theorems.hex_1f.hex_98.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_TotalIdentity_full_af5938e1a76c
import Theorems.hex_a5.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_VandermondeOfHomogeneous_full_9b0ccb5fcbca
import Theorems.hex_c0.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_XBound_full_c479e7c8abda
import Theorems.hex_70.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_XOverPrime_full_e59709189991
import Theorems.hex_34.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
import Theorems.hex_37.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.TestRest
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {j k : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.TestRest
theorem _root_.solution [Nonempty Ψ] (hj : 1 ≤ j) (hk : 1 ≤ k) (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (B₀ : ℕ)
    (Q : Ψ → ℕ → RP Ψ (j + k)) (hB : 4 * Fintype.card Ψ * (j + k) ^ 2 ≤ B₀)
    (hQ : IsDecomp (testPoly j) Q) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ B₀ < p) :
    |∑ p ∈ S, ∑ τ, ∑ m ∈ Finset.Icc 1 (j + k), restTerm j p (frob p τ) m (Q τ m)| ≤
      1.6 * (((dimX Ψ (j + k) j : ℝ) + 1) * testDeg Ψ (j + k) j) := by
  let e : Ψ ≃ Fin (Fintype.card Ψ) := Fintype.equivFin Ψ
  have hf1 : 1 ≤ Fintype.card Ψ := Fintype.card_pos
  let bot : Bool := decide (k ≤ j)
  have hsmall : RestTerms.IsSmallBlock j k bot := by
    refine ⟨fun h => by simpa [bot] using h, fun h => ?_⟩
    have : ¬ k ≤ j := by simpa [bot] using h
    omega
  obtain ⟨ε, hε, hfib⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      RestTerms.fibClass (Fintype.card Ψ) j k bot = ε • rl e j k (fibClass j) := by
    rcases fib_sg (j := j) (k := k) e bot with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_smul, one_smul]⟩
  have hmu := mu_eq (j := j) (k := k) e bot rfl
  have hn : RestTerms.nDim (Fintype.card Ψ) j k = dimX Ψ (j + k) j := by
    have : j + k - j = k := by omega
    simp only [RestTerms.nDim, dimX, this, mul_assoc]
  have hrest : RestTerms.restPoly (Fintype.card Ψ) j k bot = ε • rl e j k (testPoly j) := by
    unfold RestTerms.restPoly testPoly
    rw [hmu, hfib, hn, map_mul, map_pow, mul_smul_comm]
  have hdeg : RestTerms.degPoly (Fintype.card Ψ) j k bot =
      ε • rl e j k (muSmall j ^ dimX Ψ (j + k) j * fibClass j) := by
    unfold RestTerms.degPoly
    rw [hmu, hfib, hn, map_mul, map_pow, mul_smul_comm]
  let Q' : Fin (Fintype.card Ψ) → ℕ → RestTerms.Roots (Fintype.card Ψ) j k :=
    fun τ m => ε • rl e j k (Q (e.symm τ) m)
  have hdec : RestTerms.IsPsumDecomp (Fintype.card Ψ) j k
      (RestTerms.restPoly (Fintype.card Ψ) j k bot) Q' := by
    refine ⟨fun τ m h1 h2 => ?_, ?_⟩
    · have h := (hQ.1 (e.symm τ) m h1 h2).rename_isHomogeneous
        (f := fun x : Ψ × Fin (j + k) => (e x.1, x.2))
      have h3 := (isHomogeneous_C (Fin (Fintype.card Ψ) × Fin (j + k)) ε).mul h
      rw [zero_add] at h3
      simp only [Q', smul_eq_C_mul]
      exact h3
    · rw [hrest, hQ.2, (Equiv.sum_comp e _).symm]
      simp only [Q', map_sum, Finset.smul_sum, map_mul, Equiv.symm_apply_apply, psumAt_eq,
        mul_smul_comm]
  let σ : ℕ → ℕ → Fin (Fintype.card Ψ) → Fin (Fintype.card Ψ) × Bool :=
    fun p n τ => conv e (frob p (e.symm τ) (n - 1))
  have hat : ∀ p, RestTerms.restAt (Fintype.card Ψ) j k (flagI e j k) 1 σ Q' p =
      ε * ∑ τ, ∑ m ∈ Finset.Icc 1 (j + k), restTerm j p (frob p τ) m (Q τ m) := by
    intro p
    have hterm : ∀ (τ : Ψ) (m n : ℕ), RestTerms.restTerm (Fintype.card Ψ) j k (flagI e j k) σ Q' p (e τ) m n =
        ε * (((p : ℝ) ^ ((n + 1) * m))⁻¹ * m * degFl (pLie j (m - 1) (frob p τ n) * Q τ m)) := by
      intro τ m n
      unfold RestTerms.restTerm
      simp only [σ, Q', Equiv.symm_apply_apply, Nat.add_sub_cancel, lie_eq, mul_smul_comm,
        ← map_mul, map_smul, flagI_rl, smul_eq_mul]
      ring
    have hin : ∀ (τ : Ψ) (m : ℕ),
        ∑' n, RestTerms.restTerm (Fintype.card Ψ) j k (flagI e j k) σ Q' p (e τ) m n =
          ε * (m * ∑' n : ℕ, ((p : ℝ) ^ m)⁻¹ ^ (n + 1) * degFl (pLie j (m - 1) (frob p τ n) * Q τ m)) := by
      intro τ m
      simp_rw [hterm]
      rw [tsum_mul_left]
      congr 1
      refine Eq.trans (tsum_congr fun n => ?_) (tsum_mul_left (a := (m : ℝ)))
      rw [inv_pow, ← pow_mul, mul_comm m (n + 1)]
      ring
    have hsub : ∀ τ : Ψ, ∑ m ∈ Finset.Icc 1 (j + k), restTerm j p (frob p τ) m (Q τ m) =
        ∑ m ∈ Finset.Icc 2 (j + k), Real.log p *
          (m * ∑' n : ℕ, ((p : ℝ) ^ m)⁻¹ ^ (n + 1) * degFl (pLie j (m - 1) (frob p τ n) * Q τ m)) := by
      intro τ
      have h := Finset.sum_subset (s₁ := Finset.Icc 2 (j + k)) (s₂ := Finset.Icc 1 (j + k))
        (f := fun m => restTerm j p (frob p τ) m (Q τ m))
        (fun x hx => by
          rw [Finset.mem_Icc] at hx ⊢
          omega)
        (fun x hx hnx => by
          rw [Finset.mem_Icc] at hx hnx
          unfold restTerm
          rw [if_neg (by omega)])
      rw [← h]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      unfold restTerm
      rw [if_pos hm.1, mul_assoc]
    unfold RestTerms.restAt
    rw [(Equiv.sum_comp e _).symm]
    simp only [hin, hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have htsum : ∀ g : ℕ → ℝ,
      ∑' p : RestTerms.primesOver (↑S : Set ℕ) (B₀ : ℝ), g p.1 = ∑ p ∈ S, g p := by
    intro g
    let e2 : RestTerms.primesOver (↑S : Set ℕ) (B₀ : ℝ) ≃ {p // p ∈ S} :=
      { toFun := fun p => ⟨p.1, by simpa using p.2.1⟩
        invFun := fun p => ⟨p.1, by simpa using p.2, (hS _ p.2).1, by exact_mod_cast (hS _ p.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Finset.tsum_subtype S g]
    exact e2.tsum_eq (fun p => g p.1)
  have hB' : 4 * ((Fintype.card Ψ : ℕ) : ℝ) * ((j + k : ℕ) : ℝ) ^ 2 ≤ (B₀ : ℝ) := by
    exact_mod_cast hB
  have hmain := (GroundTheory.Heights₂.Heights.RestTerms.RestBound.imp
    GroundTheory.Heights₂.Heights.RestTerms.RestBound.full (Fintype.card Ψ) j k hf1 hj hk bot hsmall
    (flagI e j k) (isFlag e rfl) 1 one_pos (↑S) (fun p hp => (hS p hp).1) (B₀ : ℝ) hB' σ Q' hdec).2
  rw [htsum (RestTerms.restAt (Fintype.card Ψ) j k (flagI e j k) 1 σ Q')] at hmain
  simp only [hat] at hmain
  have hI : flagI e j k (RestTerms.degPoly (Fintype.card Ψ) j k bot) = ε * testDeg Ψ (j + k) j := by
    rw [hdeg, map_smul, flagI_rl]
    rfl
  have hpos : 0 < testDeg Ψ (j + k) j := (GlobalTheory.T.test_polynomial_shift_total Ψ (j + k) j hj (by omega)).2.1
  have habs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  rw [← Finset.mul_sum, abs_mul, habs, one_mul, hI, abs_mul, habs, one_mul, abs_of_pos hpos, hn] at hmain
  calc _ ≤ _ := hmain
    _ = _ := by ring
end GlobalTheory.CompanionTheory.Ar.Top.TestRest

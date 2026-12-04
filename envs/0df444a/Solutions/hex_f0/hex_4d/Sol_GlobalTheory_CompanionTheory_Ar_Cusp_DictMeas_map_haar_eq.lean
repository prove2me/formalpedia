-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas.map_haar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:14:29.072897+00:00
-- url     : https://prove2.me/submissions/43e9e847-d9ed-4b09-a376-2c5ab266187b

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_36.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PMajorantStabCompact
import Definitions.hex_85.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallAutomorphismInverseExists
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_8a.hex_13.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityOfBallPotentialStatement
import Definitions.hex_12.hex_52.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityChangeOfVariablesStatement
import Definitions.hex_be.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HaarPushforwardEqBallDensity
import Theorems.hex_0b.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_DictMeas_map_haar_eq_smul
import Theorems.hex_95.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_DictMeas_ballMeas_image
import Theorems.hex_7b.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_DictMeas_ballDens_transform
import Theorems.hex_4e.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_DictMeas_ballMeas_compact_lt_top
import Theorems.hex_e9.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_DictMeas_ballMeas_ne_zero
import Theorems.hex_54.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_DictMeas_ballMeas_restrict
import Theorems.hex_1d.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_CuspTieOn_restrict
import Theorems.hex_b1.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BallInverse_isOpen_ballDom
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_9c.hex_7c.Thm_GroundTheory_Automorphic_AdelicGLn_locallyCompactSpace
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_1f.hex_98.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdaptedReduction_proof_1cd2a45cdb0c
import Theorems.hex_46.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdelicCovolumeFinite_proof_ee0a0cdb2fac
import Theorems.hex_1b.hex_31.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdelicLatticeDictionary_proof_402567d28bfb
import Theorems.hex_71.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchCovolumeBound_proof_ea3ff70f6ee5
import Theorems.hex_5c.hex_87.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchInvariant_proof_c3cce6e49c61
import Theorems.hex_04.hex_44.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchLatticeDiscrete_proof_fb679be34432
import Theorems.hex_79.hex_59.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchimedeanUnitaryEquiv_proof_25d4b4cbb279
import Theorems.hex_46.hex_69.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArithmeticCovolumeFinite_proof_3bb26052265c
import Theorems.hex_56.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_BoundedGenerators_proof_05a02d77ca4f
import Theorems.hex_84.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_BoundedIndexSubgroupsFinite_proof_d47a3a3c2955
import Theorems.hex_dc.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_BoundedInverseCompact_proof_286c88a5bb3c
import Theorems.hex_9d.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_CoeffLatticeBasis_proof_f51436b10350
import Theorems.hex_4a.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ComplementArchCocompact_proof_286b4b63e536
import Theorems.hex_db.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ComplementExtension_proof_b489f5d0bce6
import Theorems.hex_2c.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ComplementForm_proof_bdb227fda16c
import Theorems.hex_b5.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ComplementLattice_proof_1c65f8cd215a
import Theorems.hex_c3.hex_13.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_CongruenceLift_proof_bd6aee9b929d
import Theorems.hex_8f.hex_61.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_CongruenceUnitsFiniteIndex_proof_eec00df32b44
import Theorems.hex_3b.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_CoordEmbedBasis_proof_0ebb0c03bf39
import Theorems.hex_bd.hex_28.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_CoordLatticeFullRank_proof_2e8df524b479
import Theorems.hex_c9.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_DiscreteFundamentalDomain_proof_acd672081314
import Theorems.hex_05.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_DoubleCosetCovolume_proof_725d3a3e6c3f
import Theorems.hex_d1.hex_21.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_DualLatticeMultiple_proof_499a36cc5a42
import Theorems.hex_b0.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_EigenReflectionMaps_proof_a091c329dbe0
import Theorems.hex_98.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_EigenReflection_proof_0d7973f3a77a
import Theorems.hex_a2.hex_11.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_EigenspacesOrthogonal_proof_a9492236de26
import Theorems.hex_4b.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_GramAtData_proof_6f69e474274d
import Theorems.hex_0a.hex_41.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_GramDetermines_proof_79ef8cd0a48a
import Theorems.hex_b6.hex_87.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HaarParabolicCoordinates_proof_c5f720c5feb9
import Theorems.hex_9d.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermAtPlace_proof_4b36a3148377
import Theorems.hex_57.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HyperbolicPairTransitive_proof_92693f740236
import Theorems.hex_e3.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IdealClassesFinite_proof_91676186b289
import Theorems.hex_16.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ImaginaryLatticeCocompact_proof_764604f0b749
import Theorems.hex_62.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IndexLeDet_proof_4528185bce26
import Theorems.hex_81.hex_77.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IntegerSmallAtPlaces_proof_9e12b04b2c82
import Theorems.hex_bf.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IntegralFamilyBound_proof_7a4c2f6a6300
import Theorems.hex_04.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IntegralFormCovolume_proof_30b87a3181e1
import Theorems.hex_4b.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IsotropicScaling_proof_25d91be13206
import Theorems.hex_36.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IsotropicSplit_proof_00d53b2dc66f
import Theorems.hex_1a.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_KTransitive_proof_f512545d214c
import Theorems.hex_ce.hex_62.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LatticeOrbitsFinite_proof_7aa74a0582e3
import Theorems.hex_36.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LatticePointsBelowFinite_proof_869990a84eb7
import Theorems.hex_d2.hex_88.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LenCauchySchwarz_proof_7749004b24fc
import Theorems.hex_23.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LenSq_proof_189de68b9718
import Theorems.hex_28.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineCoeffsFG_proof_53ed2500803f
import Theorems.hex_57.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_proof_66015f12a39d
import Theorems.hex_d9.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineIndexCoeffs_proof_72aef7f7030f
import Theorems.hex_de.hex_45.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineIndexNeZero_proof_a8fe4bc038ad
import Theorems.hex_af.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineNormalForm_proof_273300c6540e
import Theorems.hex_37.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LinePairOrbitsFinite_proof_09504d4235de
import Theorems.hex_74.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineStabHaar_proof_92e94f50cacd
import Theorems.hex_43.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MahlerCompactness_proof_5174a6040fc4
import Theorems.hex_71.hex_26.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MajorantBound_proof_9ec71288b161
import Theorems.hex_c3.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MajorantExists_proof_4b92f33fe38c
import Theorems.hex_fb.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MajorantStabCompact_proof_8a42fe3e09f1
import Theorems.hex_dc.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MajorantTransport_proof_514548fba2de
import Theorems.hex_09.hex_18.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MinkowskiVolumeForm_proof_49d10ac54218
import Theorems.hex_3c.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ParabolicDecomposition_proof_8d53759de1b8
import Theorems.hex_c6.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_PhaseOnMinus_proof_48d95d45b63d
import Theorems.hex_74.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_RadicalTorusModulus_proof_727a634b1819
import Theorems.hex_c3.hex_72.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_RationalUnipotent_proof_758aa28dabbc
import Theorems.hex_ed.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ReducedBasisBound_proof_863981f97e76
import Theorems.hex_f9.hex_95.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ScalingLaw_proof_08e97b3dc7f3
import Theorems.hex_a0.hex_90.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_SemidirectCovering_proof_41357b0bc592
import Theorems.hex_02.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_SemidirectHaar_proof_026c949566ef
import Theorems.hex_3d.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ShortVectorIsotropic_proof_e968e09dc108
import Theorems.hex_0d.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ShortestVectorIndex_proof_79d11cd3cb08
import Theorems.hex_15.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerCovolumeFinite_proof_f9484ef5d1d7
import Theorems.hex_04.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_proof_35a9289cdb94
import Theorems.hex_7d.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_TorusEmbedding_proof_66674c159269
import Theorems.hex_7e.hex_50.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_TorusIntegralHomogeneous_proof_e9e3b395e12d
import Theorems.hex_35.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_TorusModulus_proof_073feb9c2335
import Theorems.hex_bf.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_TraceHermNondegenerate_proof_d7dac07170ad
import Theorems.hex_9e.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnfoldAlongSubgroup_proof_8811d6ae2d7b
import Theorems.hex_f5.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnfoldOrbit_proof_05a8d999f3c7
import Theorems.hex_67.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnfoldingIntegral_proof_b9fae41b4f39
import Theorems.hex_f2.hex_db.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnfoldingTorus_proof_c2bfd1b3fbdd
import Theorems.hex_5d.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnipRadicalOfRational_proof_ae3848338c2e
import Theorems.hex_06.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnipotentCentral_proof_9303ffd6bb64
import Theorems.hex_55.hex_37.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnipotentCocompact_proof_f616c70de93d
import Theorems.hex_48.hex_66.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnipotentCoordProper_proof_9a2aa3ba6787
import Theorems.hex_6b.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnipotentHorizontal_proof_c8d8960800f0
import Theorems.hex_50.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnipotentModulus_proof_b67cee2dd98a
import Theorems.hex_3a.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnitsInvHaar_proof_7af59dfd863c
import Theorems.hex_a8.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_VecAtNeZero_proof_8dea7b49204d
import Theorems.hex_e5.hex_af.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_VectorOrbitsFinite_proof_a256cbf4870a
import Theorems.hex_5b.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_VolumeFormIntComb_proof_a5a660311a82
import Theorems.hex_ae.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightPos_proof_4e5108f9db6f
import Theorems.hex_45.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightedIndexBound_proof_f3aeb1858a2f
import Theorems.hex_96.hex_be.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightedLenSmul_proof_6539913efe84
import Theorems.hex_70.hex_97.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightedNormSq_proof_e276cf8a1735
import Theorems.hex_a3.hex_87.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightedSpaceDim_proof_dc1c58ada665
import Theorems.hex_80.hex_54.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WittPartner_proof_a6df1f660009
import Theorems.hex_31.hex_93.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_AnalyticImplicitChart_proof_243fc403b1d4
import Theorems.hex_7e.hex_92.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_CriticalFlatNotInjective_proof_f80efec1da54
import Theorems.hex_4d.hex_81.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_GermFiniteProjection_proof_717bd219ddcc
import Theorems.hex_da.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_HolomorphicKernelFibre_proof_df2bd597bf1a
import Theorems.hex_f7.hex_64.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_InjectiveHolomorphicInverse_proof_0b742c511c74
import Theorems.hex_0a.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_InjectiveHolomorphicJacobianNeZero_proof_bcf6e9d8a02c
import Theorems.hex_5e.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_RegularLocusDense_proof_ee86a3a1f765
import Theorems.hex_ff.hex_39.Thm_P2M_GroundTheory_Heights__Heights_InjectiveHolomorphicDerivNeZero_proof_0e516cf86a2c
import Theorems.hex_6f.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFHoriz_proof_6881e5826e1b
import Theorems.hex_83.hex_78.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HoloInjDerivInj_proof_d7bf23f101fa
import Theorems.hex_14.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_AvoidMatrixLemma_proof_0f334d417533
import Theorems.hex_fc.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_CuspWeightBound_proof_31f7e20228db
import Theorems.hex_ba.hex_58.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_InteriorDichotomy_proof_b0e821975e21
import Theorems.hex_c7.hex_77.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_LimitInEpsilon_proof_3338cae8e7d1
import Theorems.hex_df.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_MeanCountBound_proof_dd46c9249e3c
import Theorems.hex_1c.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_MeanCuspWeight_proof_32c9c0ca2d1b
import Theorems.hex_64.hex_78.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_MeanLogPlus_proof_f7db838e7927
import Theorems.hex_36.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_MinkowskiCovolumeBound_proof_2210cebcfdbc
import Theorems.hex_18.hex_71.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_PackingCount_proof_c832f8e4db65
import Theorems.hex_3f.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_ReductionSmallFirst_proof_5e769827ac89
import Theorems.hex_18.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_ReductionSmallLast_proof_9930e9497297
import Theorems.hex_c7.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_ShortVectorsOrthogonal_proof_ba0cb89396c9
import Theorems.hex_8f.hex_89.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_TailBound_proof_a89478a3b5fc
import Theorems.hex_4a.hex_17.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_TelescopeMetric_proof_6cf8272cfc27
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
open scoped Pointwise NNReal
open Measure
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
theorem _root_.solution (F : UnivFam E Ψ j j' n g Λ) (Δ : GroupDict F)
    (μ : Measure (archUnitary Δ.h (Pi.basisFun E (Fin (j + j'))))) [μ.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ.map Δ.π =
      c • (volume.restrict (ballDom F.q)).withDensity fun t => ENNReal.ofReal (ballDens F.q t) := by
  have hD : IsOpen (ballDom F.q) := BallInverse.isOpen_ballDom F.q
  haveI : LocallyCompactSpace (ballDom F.q) := hD.locallyCompactSpace
  have hmem : ∀ a, Δ.π a ∈ ballDom F.q := fun a => Δ.π_range ▸ Set.mem_range_self a
  choose A Gf hA hG hπA hpot using Δ.act
  have hAD : ∀ a, ∀ t ∈ ballDom F.q, A a t ∈ ballDom F.q := by
    intro a t ht
    rw [← Δ.π_range] at ht
    obtain ⟨b, rfl⟩ := ht
    rw [← hπA]
    exact hmem _
  let π' : archUnitary Δ.h (Pi.basisFun E (Fin (j + j'))) → ballDom F.q := fun a => ⟨Δ.π a, hmem a⟩
  let T : archUnitary Δ.h (Pi.basisFun E (Fin (j + j'))) → ballDom F.q → ballDom F.q :=
    fun a x => ⟨A a x, hAD a x x.2⟩
  have hc : Continuous π' := Δ.π_cont.subtype_mk _
  have hs : Function.Surjective π' := by
    rintro ⟨t, ht⟩
    have ht' := ht
    rw [← Δ.π_range] at ht'
    obtain ⟨b, rfl⟩ := ht'
    exact ⟨b, rfl⟩
  have hT : ∀ a, Continuous (T a) := fun a => ((hA a).continuousOn.restrict).subtype_mk _
  have hπ : ∀ a b, π' (a * b) = T a (π' b) := fun a b => Subtype.ext (hπA a b)
  have hK : IsCompact (Δ.M.stab : Set (archUnitary Δ.h (Pi.basisFun E (Fin (j + j'))))) :=
    MajorantStabCompact.proof Δ.h _ Δ.M
  have hf : ∀ a b, π' a = π' b → a⁻¹ * b ∈ (Δ.M.stab : Set (archUnitary Δ.h (Pi.basisFun E (Fin (j + j'))))) :=
    fun a b h => (Δ.π_fibre a b).mp (congrArg Subtype.val h)
  have hemb : MeasurableEmbedding (Subtype.val : ballDom F.q → Fin n → ℂ) :=
    MeasurableEmbedding.subtype_coe hD.measurableSet
  let νX : Measure (ballDom F.q) := (ballMeas F.q).comap Subtype.val
  have hνX : ∀ S, νX S = ballMeas F.q (Subtype.val '' S) := fun S => hemb.comap_apply _ S
  haveI : IsFiniteMeasureOnCompacts νX := ⟨fun C hC => by
    rw [hνX]
    exact ballMeas_compact_lt_top F.q (hC.image continuous_subtype_val) (Subtype.coe_image_subset _ _)⟩
  have hinv : ∀ a, νX.map (T a) = νX := by
    intro a
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply (hT a).measurable hS, hνX, hνX]
    have hS0 : MeasurableSet (Subtype.val '' (T a ⁻¹' S)) :=
      hemb.measurableSet_image.mpr ((hT a).measurable hS)
    have himg : A a '' (Subtype.val '' (T a ⁻¹' S)) = Subtype.val '' S := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨T a x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        have e : T a ((translHomeo hs hT hπ a).symm x) = x := (translHomeo hs hT hπ a).apply_symm_apply x
        exact ⟨_, ⟨(translHomeo hs hT hπ a).symm x, by rw [Set.mem_preimage, e]; exact hx, rfl⟩,
          congrArg Subtype.val e⟩
    have hinj : Set.InjOn (A a) (ballDom F.q) := by
      intro t ht t' ht' e
      have h1 : T a ⟨t, ht⟩ = T a ⟨t', ht'⟩ := Subtype.ext e
      exact congrArg Subtype.val ((translHomeo hs hT hπ a).injective h1)
    rw [← himg, ballMeas_image F.q (hA a) (hAD a) hinj
      (fun t ht => ballDens_transform F.q (hA a) (hG a) (hAD a) (hpot a) ht) hS0
      (Subtype.coe_image_subset _ _)]
  have h0 : νX ≠ 0 := by
    intro h
    have h1 := hνX Set.univ
    rw [h, Subtype.coe_image_univ] at h1
    exact ballMeas_ne_zero F.q ⟨_, hmem 1⟩ h1.symm
  obtain ⟨c, hc0, hct, h⟩ := map_haar_eq_smul hc hs hT hπ hK hf μ νX hinv h0
  refine ⟨c, hc0, hct, ?_⟩
  have h1 : μ.map Δ.π = (μ.map π').map Subtype.val := by
    rw [Measure.map_map measurable_subtype_coe hc.measurable]
    rfl
  rw [h1, h, Measure.map_smul, map_comap_subtype_coe hD.measurableSet, ballMeas_restrict]
  rfl
end GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas

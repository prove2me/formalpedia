-- Prove2me | solution 1 for RootFieldNumerics.tower_nef_generic_dominant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:17:36.750878+00:00
-- url     : https://prove2.me/submissions/a31a852e-b426-487d-a1bb-b541a67b9373

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MultiIsProjVarFOfRatDiv
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_69.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsLinearIndependentOfGenerates
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
import Definitions.hex_8b.hex_89.Def_Development_WeilBound_CoreStatements_FlagImmersions_TowerNefGenericDominant
import Theorems.hex_11.hex_d1.Thm_RootFieldNumerics_abel_nonneg
import Theorems.hex_d2.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_degreeGeneric_of_degree
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_11.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_PB_combLine_a
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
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
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_44.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_AddBlockBridge_full_64df81fc6855
import Theorems.hex_f1.hex_58.Thm_P2M_GroundTheory_Heights__Heights_BlockImage_full_c9e1397ed40a
import Theorems.hex_34.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_BlockSurjectivity_full_305247d2c001
import Theorems.hex_7f.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_BoundedMonomials_full_0736ffff6035
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_d9.hex_29.Thm_P2M_GroundTheory_Heights__Heights_ChartCrossRatio_full_d29cb32e248c
import Theorems.hex_c5.hex_22.Thm_P2M_GroundTheory_Heights__Heights_ChartDenominatorAlt_full_0e87b4d2a66c
import Theorems.hex_0c.hex_22.Thm_P2M_GroundTheory_Heights__Heights_ChartFormsAlt_full_971dbc02c5c3
import Theorems.hex_28.hex_65.Thm_P2M_GroundTheory_Heights__Heights_ChartLatNmSection_full_a892bc2c93bc
import Theorems.hex_eb.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_ChartLatSection_full_75416e7ed9ad
import Theorems.hex_42.hex_77.Thm_P2M_GroundTheory_Heights__Heights_ChartMetric_full_9c7e89b0055f
import Theorems.hex_93.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_ChartPrimality_full_01a96ae1ae80
import Theorems.hex_69.hex_92.Thm_P2M_GroundTheory_Heights__Heights_ChartRingDescription_full_b8bd6662c907
import Theorems.hex_bf.hex_db.Thm_P2M_GroundTheory_Heights__Heights_ChartVanishing_full_6c0e0298b8ac
import Theorems.hex_de.hex_48.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_full_a1a443495caf
import Theorems.hex_b4.hex_42.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_full_170d305c33fb
import Theorems.hex_87.hex_07.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_full_3c77610d8bea
import Theorems.hex_3e.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_ConePointsConverse_full_28c3391a35e2
import Theorems.hex_9d.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_ConePoints_full_c0ca0c89810b
import Theorems.hex_a1.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_full_547ff2563870
import Theorems.hex_2c.hex_87.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_birational_7092d53bf062
import Theorems.hex_fc.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_DualBasisExists_full_25f95070efe9
import Theorems.hex_91.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_ExtensionDimension_full_0bbf9f3d1da7
import Theorems.hex_98.hex_da.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_full_c041cab9ec81
import Theorems.hex_16.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_FibreCompDimZ_full_59e81587ef0f
import Theorems.hex_50.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_FibrePoints_full_9f933551fcfe
import Theorems.hex_19.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_full_8d5f762e8d7e
import Theorems.hex_d3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_full_ac03394930d4
import Theorems.hex_a9.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_full_b68354a103bc
import Theorems.hex_58.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_full_6e6f900afb9f
import Theorems.hex_ae.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_full_3e83791d07cb
import Theorems.hex_88.hex_59.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_full_1ae94674fa8c
import Theorems.hex_5c.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_full_b71e103d3043
import Theorems.hex_56.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_full_2dd95aaf6200
import Theorems.hex_3c.hex_72.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_full_86bdbec1ad71
import Theorems.hex_8c.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_full_0f663b3745c8
import Theorems.hex_36.hex_75.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_full_5a5c38a32bde
import Theorems.hex_3a.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_full_0f2f0f58e172
import Theorems.hex_6f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_full_5ed47ff014e6
import Theorems.hex_d0.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_full_4432b4029401
import Theorems.hex_17.hex_08.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_full_6df51af375e0
import Theorems.hex_b1.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_full_445a4fc5d4ad
import Theorems.hex_17.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_full_f0ce13bb1efa
import Theorems.hex_4e.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_full_8f84846f6911
import Theorems.hex_e5.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_full_6a25c94c4fbb
import Theorems.hex_c3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_full_d8fe33f0d33f
import Theorems.hex_1e.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_full_9a265befc0bd
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_be.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_full_8a29ddac6ae8
import Theorems.hex_f2.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_full_ddb66bf62e3b
import Theorems.hex_a0.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_full_43857f204b40
import Theorems.hex_bd.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaContracted_full_172c369c81be
import Theorems.hex_15.hex_89.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_full_0a5670f550c6
import Theorems.hex_83.hex_15.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_full_6877e7527e38
import Theorems.hex_12.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_full_0c9654587864
import Theorems.hex_0b.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_full_d903e62f16ff
import Theorems.hex_6e.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_full_96f7f7138ed3
import Theorems.hex_65.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_full_2a21a1de630e
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_ba.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_full_e01f5bc142f0
import Theorems.hex_58.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_GeometricArithmeticNumbers_full_30bb522e8652
import Theorems.hex_23.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HadamardGramBound_full_0484081203b9
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_38.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isProjVarF_map_of_isArithVar_8e4f09670e35
import Theorems.hex_c1.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HomogGeneratorsExist_full_216d352268dc
import Theorems.hex_2a.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_IdealIndexPlaces_full_5b72423d527c
import Theorems.hex_49.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_full_6783f27ff1f2
import Theorems.hex_45.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_full_2ed6f60b95ac
import Theorems.hex_05.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_BlockSurjectivity_full_52b6addcec55
import Theorems.hex_21.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_BoundedMonomials_full_4c5588b2e8cc
import Theorems.hex_7a.hex_75.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartCrossRatio_full_df9e48e30a43
import Theorems.hex_1d.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartDenominatorAlt_full_770387a1d5ff
import Theorems.hex_7a.hex_12.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartFormsAlt_full_13c231b3778a
import Theorems.hex_d3.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartMetric_full_42dd43330413
import Theorems.hex_71.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartPrimality_full_dcd28b957a8d
import Theorems.hex_06.hex_88.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartRingDescription_full_793e733c72ab
import Theorems.hex_69.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartVanishing_full_bb7c8052ffd6
import Theorems.hex_1f.hex_31.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ConePointsConverse_full_2565a0609351
import Theorems.hex_ad.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ConePoints_full_fa0ce1b6d7e3
import Theorems.hex_36.hex_14.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ExtensionDimension_full_9b47fceea694
import Theorems.hex_9b.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_HadamardGramBound_full_22bbee72a2e9
import Theorems.hex_be.hex_42.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_LatticePacking_full_504c7cc77e77
import Theorems.hex_92.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_LatticePointCount_full_546eb22f8253
import Theorems.hex_33.hex_74.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_LineDegreeBundle_full_17a5038705ef
import Theorems.hex_e2.hex_10.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_full_0778bb385034
import Theorems.hex_5c.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockModel_full_e8ca7794d97c
import Theorems.hex_e2.hex_94.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_full_2486f912b8d5
import Theorems.hex_aa.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_PointHeightDegree_full_399e0f5714a7
import Theorems.hex_9d.hex_55.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionCycle_full_ce12c69cc847
import Theorems.hex_bb.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionInjectivity_full_16fb17f21127
import Theorems.hex_f5.hex_74.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_full_9d5412eac2fb
import Theorems.hex_20.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSections_full_0d43ae479e61
import Theorems.hex_fd.hex_52.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SupNormEquality_full_22323d5525e6
import Theorems.hex_cb.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_WeightedDegree_full_8ac5abc57209
import Theorems.hex_af.hex_03.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_full_f3f66bf04657
import Theorems.hex_97.hex_68.Thm_P2M_GroundTheory_Heights__Heights_LatticeLineExists_full_3baa722ac20e
import Theorems.hex_3a.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_LatticePacking_full_d76969673ca8
import Theorems.hex_69.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_LatticePointCount_full_2a434e9d5a3b
import Theorems.hex_50.hex_55.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_full_fd16d306f769
import Theorems.hex_80.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_LineIdealDual_full_44d698489816
import Theorems.hex_80.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_full_c65cd628d2cf
import Theorems.hex_79.hex_32.Thm_P2M_GroundTheory_Heights__Heights_MonomialMapNorm_full_5f266cd2f16a
import Theorems.hex_f9.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_MonomialMap_full_9fddd5520a47
import Theorems.hex_ff.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AssociatedMultiHomogPrime_full_5416d4f8697b
import Theorems.hex_56.hex_65.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_full_27b78af63e63
import Theorems.hex_a5.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ColonMultiHomog_full_3c31a3970a42
import Theorems.hex_8a.hex_33.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumber_full_ee704963d4c9
import Theorems.hex_50.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByForm_full_0c66abb922ae
import Theorems.hex_74.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutPieces_full_9be0f785df3c
import Theorems.hex_58.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTClosure_full_387bac3abff8
import Theorems.hex_cf.hex_82.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTEventuallyConst_full_76382d88c543
import Theorems.hex_53.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTOfUnitSteps_full_d76226a470e7
import Theorems.hex_4b.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DiffStepExpansion_full_6946d5894041
import Theorems.hex_48.hex_46.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimStrictDrop_full_79815419df15
import Theorems.hex_ee.hex_36.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EventualValueFacts_full_1343954b1686
import Theorems.hex_b9.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_full_2b57b4d2e6f6
import Theorems.hex_36.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepLength_full_d5706813b6b6
import Theorems.hex_23.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericPieceRank_full_d5874b23092e
import Theorems.hex_88.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceFree_full_cc691bbcb599
import Theorems.hex_cf.hex_27.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceQuot_full_7edb3c42e515
import Theorems.hex_a6.hex_98.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbDegBound_full_691111804308
import Theorems.hex_98.hex_17.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnCut_full_f4fcd26110e0
import Theorems.hex_bb.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnVanishBlock_full_2dc75e0b6f64
import Theorems.hex_7e.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAssoc_full_e4a37910a9db
import Theorems.hex_24.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumIsFieldIntersection_full_0557d8ce7b6a
import Theorems.hex_cb.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumOfFiltration_full_168c8be204f7
import Theorems.hex_1c.hex_36.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumVanish_full_2a840cdbfb6a
import Theorems.hex_b6.hex_25.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MixedDiffLinear_full_5651e788a99f
import Theorems.hex_61.hex_59.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_full_a6913b264424
import Theorems.hex_5b.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeCriterion_full_79502d829842
import Theorems.hex_84.hex_39.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrimeFiltration_full_2db4fff2cfec
import Theorems.hex_5b.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RelevantDimGe_full_9f97c7a61be3
import Theorems.hex_ff.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialCycleEval_full_8fe07c1aa7fb
import Theorems.hex_db.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialDimBound_full_e8abe55b867c
import Theorems.hex_d7.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_full_47011ebc762b
import Theorems.hex_0c.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealMultiHomog_full_2811bc85ebb5
import Theorems.hex_36.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealSurj_full_77390cb64252
import Theorems.hex_d3.hex_94.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialMultAt_full_bee9ac9009be
import Theorems.hex_96.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialPieceRank_full_07a10348de93
import Theorems.hex_b8.hex_56.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TopDimMinimal_full_dd96a1e44d7a
import Theorems.hex_6c.hex_56.Thm_P2M_GroundTheory_Heights__Heights_OneBlockModel_full_99eb6f6716e9
import Theorems.hex_aa.hex_03.Thm_P2M_GroundTheory_Heights__Heights_OneBlockPoints_full_6c34befbb2e1
import Theorems.hex_ec.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_OneBlockStandard_full_cb9727993b09
import Theorems.hex_bf.hex_87.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_full_a5b1dec7ff9b
import Theorems.hex_d3.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_PlurisubharmonicMetric_full_b82c73632024
import Theorems.hex_aa.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_PointHeightDegree_full_53a9c47f0a4d
import Theorems.hex_9e.hex_51.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_full_95d9082050e7
import Theorems.hex_9c.hex_18.Thm_P2M_GroundTheory_Heights__Heights_ReadsMul_full_d3ab88631670
import Theorems.hex_5c.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_SectionCycle_full_33250071a5bc
import Theorems.hex_08.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_SectionInjectivity_full_9f8e8b419ded
import Theorems.hex_19.hex_55.Thm_P2M_GroundTheory_Heights__Heights_SectionNorm_full_a4ae68f1fe0c
import Theorems.hex_86.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_full_2910c7d29be4
import Theorems.hex_ef.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_SmallSections_full_5e9ac13d4dcc
import Theorems.hex_01.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_SpanningAtDominantWeight_full_1b4d3374b053
import Theorems.hex_70.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_SupNormEquality_full_aa9459dde4cb
import Theorems.hex_b6.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartDomain_full_63404e90a7dd
import Theorems.hex_c8.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartTorsion_full_eff1c51b0103
import Theorems.hex_e5.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowFormHomog_full_65ad1b6457fc
import Theorems.hex_fe.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowSecDvd_full_b65f56a48535
import Theorems.hex_c4.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_CodimOnePrimeAvoid_full_4c3c2858927e
import Theorems.hex_a3.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreClosedComponent_full_9b72a19dbb39
import Theorems.hex_ff.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCompDim_full_c1ccb373b3b3
import Theorems.hex_16.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCut_full_53bf62ae21fa
import Theorems.hex_c8.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FiniteOrd_full_de3687cec453
import Theorems.hex_b5.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GaussDVR_full_7bc826b94cd6
import Theorems.hex_37.hex_95.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenChowIrreducible_full_e2edc04f07c1
import Theorems.hex_90.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecDomain_full_aacdd22029c9
import Theorems.hex_47.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecKer_full_af1f18264478
import Theorems.hex_f0.hex_07.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenericFibreDrop_full_959c0db1119a
import Theorems.hex_1e.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_IncidenceNull_full_c0388e22a0dc
import Theorems.hex_82.hex_67.Thm_P2M_GroundTheory_Heights__Heights_Vertical_LengthDecomp_full_8c462bc5a676
import Theorems.hex_c7.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormDvd_full_799e373b4e84
import Theorems.hex_e2.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormEval_full_81cff2ee7885
import Theorems.hex_b8.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormIrreducible_full_5caaa0159231
import Theorems.hex_72.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormLocalization_full_1e813d5473c2
import Theorems.hex_e7.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormLength_full_787411ed14ea
import Theorems.hex_35.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParAlgIndep_full_2806eb7d8526
import Theorems.hex_f8.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParDVRIsDVR_full_cba5bd2e1390
import Theorems.hex_3e.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParFracIsFractionRing_full_98a638335fb7
import Theorems.hex_52.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveScale_full_2b8f4f38918e
import Theorems.hex_f2.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveUnit_full_f1284a905258
import Theorems.hex_b2.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ResidueAlgIndep_full_bf95dcbe41bb
import Theorems.hex_f0.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFieldChange_full_f3233ff86989
import Theorems.hex_73.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgField_full_4fee2338bcc2
import Theorems.hex_f2.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFinite_full_935894b0c4a4
import Theorems.hex_b1.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBFinite_full_a62b2d10049c
import Theorems.hex_9d.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBGeneric_full_5970e19a3861
import Theorems.hex_aa.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBTorsionFree_full_e6d4f7fde531
import Theorems.hex_9d.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecIdealOfPrime_full_a1cfa439293b
import Theorems.hex_41.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecCompDim_full_3408a2e6d272
import Theorems.hex_47.hex_48.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecFirstNeField_full_7383cad05322
import Theorems.hex_89.hex_05.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecMax_full_884e12acb501
import Theorems.hex_db.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertSpec_full_3835caba40f9
import Theorems.hex_bf.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertTermEq_full_44bafdd0e674
import Theorems.hex_a5.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_WeightedDegree_full_6b454aa97bd9
import Theorems.hex_ad.hex_df.Thm_P2M_GroundTheory_Heights__Heights_YPlusArithVar_full_04c3025e0412
import Theorems.hex_2b.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_YPlusMetric_full_1956a14f4b3a
import Theorems.hex_bf.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_YPlusSec_full_58c4b61f22bd
import Theorems.hex_b9.hex_46.Thm_P2M_GroundTheory_Heights__Heights_YPlusSmall_full_4bd1ee52d1bc
import Theorems.hex_0a.hex_54.Thm_P2M_GroundTheory_Heights__Heights_YPlusSupSmall_full_dc5bb3b1f27e
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_c3.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_multilin_thm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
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
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics
namespace RootFieldNumerics
theorem _root_.solution : PB.NefPol → PB.Inputs → ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (T : RootTower Ψ N) (R : RealTower T), R.Smooth → R.Flat → ∀ B c, (∀ lam : Wt Ψ N, Dominant lam → (T.M B c).NefGen lam 0) ∧ (T.M B c).NefGen 0 1 := by
  intro hNP hI II _ Ψ _ _ N T R hSm hFl B c
  classical
  obtain ⟨hJ, alg, -⟩ := hSm B c
  set M := T.M B c with hM
  revert hJ
  generalize R.tie B c = tie
  intro hJ
  have : CharZero M.Ω := algebraRat.charZero M.Ω
  let I : ReciprocityTheory.ChartRestriction.G.AI.I1.IFamily ℚ M.ι := fun V _ L => GroundTheory.Heights₂.Heights.NumbersDVR.intNum ℚ V L
  have hIf : ReciprocityTheory.ChartRestriction.G.AI.I1.IsFieldIntersection I :=
    GroundTheory.Heights₂.Heights.NumbersDVR.IntNumIsFieldIntersection.full _ _ _
  let Fl : Set (Option (Ψ × Fin N)) := {a | ∃ τ, ∃ i : Fin N, (i : ℕ) + 1 = N ∧ a = some (τ, i)}
  have hnef := fun n hn => (hNP hI (dimFl Ψ N) (Option (Ψ × Fin N)) (R.Sys c) Fl
    (by rintro _ ⟨τ, i, hi, rfl⟩ t; exact hFl c τ i hi t) M.K M.ι M.Ω M.y tie.Re hJ M.birational I hIf n hn).1
  have key : ∀ W : Ideal (MRing M.ι), IsArithVar W 2 → M.P ≤ W → ∃ d : (M.K → ℤ) →+ ℤ,
      (∀ L : HermLine M.ι, IsSmoothHerm L → geomDeg W L 1 = d L.a) ∧ (∀ a, 0 ≤ d (tie.Re.ref a).a) ∧
        ∀ a ∈ Fl, d (tie.Re.ref a).a = 0 := by
    intro W hW hPW
    have hWq : ReciprocityTheory.ChartRestriction.G.AI.I1.IsProjVarF (W.map (MvPolynomial.map (Int.castRingHom ℚ))) 1 :=
      GroundTheory.Heights₂.Heights.HilbertSamuel.isProjVarF_map_of_isArithVar hW
    have hup : ∀ a : M.K → ℤ, Function.update (fun _ : Fin 1 => (0 : M.K → ℤ)) 0 a = fun _ => a := by
      intro a; funext j; rw [Subsingleton.elim j 0]; simp
    let d : (M.K → ℤ) →+ ℤ := AddMonoidHom.mk'
      (fun a => I (W.map (MvPolynomial.map (Int.castRingHom ℚ))) 1 fun _ => a) fun a b => by
        have := ReciprocityTheory.ChartRestriction.G.AI.I1.multilin_thm ℚ M.ι I hIf _ 1 (fun _ => 0) 0 a b hWq
        simpa only [hup] using this
    have hpos : ∀ n : Option (Ψ × Fin N) → ℤ, (∀ a ∉ Fl, 0 ≤ n a) → 0 ≤ d (PB.combLine tie.Re.ref n).a := by
      intro n hn
      have := hnef n hn _ hWq (Ideal.map_mono hPW)
      have e : ![(PB.combLine tie.Re.ref n).a] = fun _ : Fin 1 => (PB.combLine tie.Re.ref n).a := by
        funext j; rw [Subsingleton.elim j 0]; rfl
      rw [e] at this
      exact this
    have hs : ∀ (a : Option (Ψ × Fin N)) (m : ℤ),
        (PB.combLine tie.Re.ref (Pi.single a m)).a = m • (tie.Re.ref a).a := by
      intro a m
      funext k
      rw [PB.combLine_a, Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
      simp
    have h1 : ∀ a, 0 ≤ d (tie.Re.ref a).a := by
      intro a
      have := hpos (Pi.single a 1) fun b _ => by
        by_cases hb : b = a
        · simp [hb]
        · simp [Pi.single_eq_of_ne hb]
      rwa [hs, one_smul] at this
    refine ⟨d, fun L hL => ?_, h1, fun a ha => ?_⟩
    · exact Giv.degreeGeneric_of_degree hI.degree M.K M.ι W 1 (fun _ => L) hW fun _ => hL
    · have := hpos (Pi.single a (-1)) fun b hbF => by
        have hb : b ≠ a := fun h => hbF (h ▸ ha)
        simp [Pi.single_eq_of_ne hb]
      rw [hs, neg_one_smul, map_neg] at this
      linarith [h1 a]
  refine ⟨fun lam hlam W hW hPW => ?_, fun W hW hPW => ?_⟩
  · obtain ⟨d, hd, h1, h0⟩ := key W hW hPW
    have hS : ∀ τ i, ∑ k ∈ Finset.Iic i, (-(d (M.xdeg (τ, k)) : ℝ)) = d (tie.Re.ref (some (τ, i))).a := by
      intro τ i
      rw [tie.fund_deg, map_neg, map_sum]
      simp
      rfl
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    have e0 : M.coef lam 0 none = 0 := by simp [RootModel.coef]
    rw [e0, zero_mul, zero_add]
    refine Finset.sum_nonneg fun τ _ => ?_
    have := abel_nonneg (lam τ) (fun k => -(d (M.xdeg (τ, k)) : ℝ)) (hlam τ)
      (fun i => by rw [hS]; exact_mod_cast h1 _)
      (fun i hi => by rw [hS, h0 _ ⟨τ, i, hi, rfl⟩]; simp)
    refine this.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
    have e1 : geomDeg W (M.line 1 (some (τ, k))) 1 = d (M.xdeg (τ, k)) := by
      rw [← M.x_deg 1 (τ, k)]
      exact hd _ (M.x_smooth 1 _)
    rw [e1]
    simp [RootModel.coef]
  · obtain ⟨d, hd, h1, -⟩ := key W hW hPW
    rw [Fintype.sum_option]
    have e0 : ∀ r, M.coef (0 : Wt Ψ N) 1 (some r) = 0 := fun r => by simp [RootModel.coef]
    simp only [e0, zero_mul, Finset.sum_const_zero, add_zero]
    have e1 : geomDeg W (M.line 1 none) 1 = d (tie.Re.ref none).a := by
      rw [tie.ref_none.1]
      exact hd _ M.A_smooth
    rw [e1]
    refine mul_nonneg ?_ (by exact_mod_cast h1 _)
    simp [RootModel.coef]
end RootFieldNumerics

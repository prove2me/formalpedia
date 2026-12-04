-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IsolatedPointsCountPrime_proof_062a0cd0f647
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:07:55.343192+00:00
-- url     : https://prove2.me/submissions/1200a219-62f9-4e7f-9bd6-b673bebd3ec4

import Mathlib
import Definitions.hex_81.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedPointsCountPrime
import Definitions.hex_36.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedFibreOpenPoly
import Definitions.hex_64.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StDominantFibreBound
import Definitions.hex_f5.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StImageDimLe
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_a4.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PIsolatedPointsCountPrime
import Theorems.hex_0e.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_IsolatedPointsCountPrime_exists_dim_eq_bbc9015f29f4
import Theorems.hex_4c.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_IsolatedPointsCountPrime_eval_aeval_32a7db957ad8
import Theorems.hex_cb.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IsolatedPointsCountPrime_exists_eval_ne_zero_2e56b8ffb9c8
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b2.hex_27.Thm_P2M_GroundTheory_Heights__Heights_AffineChartTrdeg_full_04ca286dcc8a
import Theorems.hex_c2.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_AreaGraphBound_full_bbf58213c4c5
import Theorems.hex_24.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_AreaGraphPartition_full_d4ccd84ed535
import Theorems.hex_4b.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_AreaGraphPiece_full_59cf8aca151e
import Theorems.hex_3b.hex_31.Thm_P2M_GroundTheory_Heights__Heights_AreaGraph_full_d251f8c175f1
import Theorems.hex_fc.hex_df.Thm_P2M_GroundTheory_Heights__Heights_AreaLinear_full_1fdb22901c2b
import Theorems.hex_6d.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_AreaMultiplicity_full_a953557bbfdb
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_56.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_CauchyBinetMinors_full_615ba47e8ef7
import Theorems.hex_f7.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_ChartChoice_full_29f76caffd2d
import Theorems.hex_e6.hex_91.Thm_P2M_GroundTheory_Heights__Heights_ChartDehomog_full_679053fe8b58
import Theorems.hex_a3.hex_35.Thm_P2M_GroundTheory_Heights__Heights_ChartFinite_full_79829d9df51a
import Theorems.hex_7f.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_ChartFirstGroupDvd_full_c6d7624a3f42
import Theorems.hex_84.hex_65.Thm_P2M_GroundTheory_Heights__Heights_ChartFirstGroupPrime_full_dd106830da8b
import Theorems.hex_e0.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_ChartHomogenise_full_34fbc98caab3
import Theorems.hex_17.hex_28.Thm_P2M_GroundTheory_Heights__Heights_ChartIncDomain_full_87facef00d8d
import Theorems.hex_b8.hex_57.Thm_P2M_GroundTheory_Heights__Heights_ChartIncOrd_full_4def12f8495e
import Theorems.hex_57.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_ChartKernel_full_30baf834fa56
import Theorems.hex_23.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_ChartLength_full_4dfe2b7ac2d1
import Theorems.hex_da.hex_83.Thm_P2M_GroundTheory_Heights__Heights_ChartLocDomain_full_9c96fe903ae8
import Theorems.hex_56.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_ChartLocalOrder_full_042cfe98eb90
import Theorems.hex_b7.hex_07.Thm_P2M_GroundTheory_Heights__Heights_ChartMaxIdeals_full_afb5f0841ab3
import Theorems.hex_90.hex_df.Thm_P2M_GroundTheory_Heights__Heights_ChartNorm_full_09fc5ec5497f
import Theorems.hex_9a.hex_95.Thm_P2M_GroundTheory_Heights__Heights_ChartResidueDegree_full_48ff06c830fe
import Theorems.hex_de.hex_48.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_full_a1a443495caf
import Theorems.hex_8e.hex_86.Thm_P2M_GroundTheory_Heights__Heights_ChowFormDimLe_full_fca68a69bbe1
import Theorems.hex_2c.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExists_full_2bc9864ecedd
import Theorems.hex_b4.hex_42.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_full_170d305c33fb
import Theorems.hex_58.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_full_457126f38340
import Theorems.hex_cc.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_ComplexJacobian_full_4c29c07b7093
import Theorems.hex_ad.hex_65.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_BadSetSmaller_full_255224605947
import Theorems.hex_4d.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_ConeAvoidsExists_full_c0880a2697fe
import Theorems.hex_c4.hex_40.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_ConeAvoidsFinite_full_a309d80d0354
import Theorems.hex_50.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_ConeAvoidsOpen_full_f8042d2dc333
import Theorems.hex_2e.hex_29.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_ConeScaling_full_ba55e5764e42
import Theorems.hex_14.hex_55.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_DiscriminantCover_full_39a85010b9b1
import Theorems.hex_42.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_full_0d80e5c1c9a1
import Theorems.hex_5d.hex_77.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FiniteProjHomInjective_full_56c51fa51007
import Theorems.hex_d0.hex_68.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FiniteProjectionsContainOpen_full_734834857214
import Theorems.hex_54.hex_87.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FiniteProjectionsGeneric_full_5a784cb787af
import Theorems.hex_ac.hex_42.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FunctionFieldDegree_full_9201c99867b1
import Theorems.hex_2d.hex_85.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_GenericPrimitive_full_245d47052731
import Theorems.hex_80.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_GenericProjectionFinite_full_cafbcebce8e3
import Theorems.hex_6c.hex_46.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_HomogDimZeroPow_full_3e031b55e28e
import Theorems.hex_9e.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_LeadIdealDim_full_404ff0673f60
import Theorems.hex_39.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_LinearFormCut_full_4275cb635bee
import Theorems.hex_e0.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_PrimitiveElementFibres_full_6b4074d84c4f
import Theorems.hex_7f.hex_80.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_SimpleRootBranch_full_2df82759c442
import Theorems.hex_07.hex_14.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_UnitaryZariskiDense_full_a8b1dc7130c7
import Theorems.hex_fd.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_ComponentOfIncIdeal_full_a2b81a0cdc1c
import Theorems.hex_87.hex_07.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_full_3c77610d8bea
import Theorems.hex_8b.hex_34.Thm_P2M_GroundTheory_Heights__Heights_ConeDimOfChowForm_full_9e025e69f84f
import Theorems.hex_e2.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ConeFibreDegree_full_485787ef1c0e
import Theorems.hex_04.hex_24.Thm_P2M_GroundTheory_Heights__Heights_ConeHyperplaneNull_full_b0e853c94fb5
import Theorems.hex_fa.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_ConeRadialIntegral_full_eee0fdff414e
import Theorems.hex_f5.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_ConeSlabBound_full_532ab7daf3e5
import Theorems.hex_20.hex_59.Thm_P2M_GroundTheory_Heights__Heights_CutOffDominated_full_0087caea43b6
import Theorems.hex_00.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_CutOffGradient_full_abe4d543b52c
import Theorems.hex_2c.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_CutOffShape_full_a8d19c12e36a
import Theorems.hex_f7.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_DehomogOrd_full_6b1361e83be2
import Theorems.hex_81.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_EmultiplicityOrd_full_b89077465753
import Theorems.hex_89.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_EnergyDensNonneg_full_facdaea476f9
import Theorems.hex_98.hex_da.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_full_c041cab9ec81
import Theorems.hex_1e.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_FrameJacobianSum_full_40dc55df1de4
import Theorems.hex_ba.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_full_e01f5bc142f0
import Theorems.hex_e4.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_GradDensSheetBound_full_046b4dbed1a6
import Theorems.hex_2a.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_GraphAreaHolomorphic_full_bab68ef35b00
import Theorems.hex_65.hex_36.Thm_P2M_GroundTheory_Heights__Heights_GraphJacContinuous_full_6bac104076c1
import Theorems.hex_fa.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HessCCompPluri_full_5e48cb0ab257
import Theorems.hex_84.hex_93.Thm_P2M_GroundTheory_Heights__Heights_ImplicitCurve_full_50cc7e590227
import Theorems.hex_62.hex_52.Thm_P2M_GroundTheory_Heights__Heights_IncIdealBelow_full_d3678c734427
import Theorems.hex_91.hex_28.Thm_P2M_GroundTheory_Heights__Heights_IncIdealDim_full_d425e65cb7d3
import Theorems.hex_49.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_full_6783f27ff1f2
import Theorems.hex_45.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_full_2ed6f60b95ac
import Theorems.hex_a5.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_AreaLinear_full_0d563da10d33
import Theorems.hex_ba.hex_78.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_ContinuousRootHolomorphic_full_513cf5bfb11c
import Theorems.hex_56.hex_95.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_ContinuousSectionHolomorphic_full_232aef24081e
import Theorems.hex_4c.hex_35.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_CriticalImageNull_full_be99fdfc50d9
import Theorems.hex_4a.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_FibreSectionsCovering_full_f81a76555a18
import Theorems.hex_83.hex_20.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_FiniteCoverPuncturedPolydisc_full_9391e6a015c6
import Theorems.hex_b9.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_FiniteMapOpen_full_9967a4fe6909
import Theorems.hex_f2.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_GeneralProjection_full_4647a922946f
import Theorems.hex_a8.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_OneComponentGeneralPoint_full_835d090ca2db
import Theorems.hex_f6.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_PolySublevel_full_7f9324be9c87
import Theorems.hex_db.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_PowerUnitCount_full_fd9ac6a23c70
import Theorems.hex_eb.hex_37.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_ProjectionCoordinateEquation_full_d00453b23a38
import Theorems.hex_14.hex_16.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_PuncturedCoverCycles_full_0ad6d23a868f
import Theorems.hex_ce.hex_de.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_RemovableHyperplane_full_7e2202c2b67a
import Theorems.hex_21.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_RiemannExtensionPolynomial_full_ccd8f2b7e904
import Theorems.hex_51.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_SliceImmersiveGeneral_full_ba75f822fe0d
import Theorems.hex_a9.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_VanishNearPoint_full_b8893974fd3a
import Theorems.hex_89.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_ZeroSetOpenMass_full_1c37d8a25554
import Theorems.hex_b6.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_IntegralIndep_full_073c45782ebc
import Theorems.hex_fe.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_LeadBlockGaussTail_full_85353560a949
import Theorems.hex_aa.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_LeadPlaneJac_full_da9eff1232cc
import Theorems.hex_a7.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_LengthFiniteAlgebra_full_9d4908d3b7ff
import Theorems.hex_50.hex_55.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_full_fd16d306f769
import Theorems.hex_8a.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_LineSliceMass_full_971684a797af
import Theorems.hex_af.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_LinearFormPrime_full_d076f9fc590d
import Theorems.hex_69.hex_55.Thm_P2M_GroundTheory_Heights__Heights_LocalGraphMass_full_9a569f28d573
import Theorems.hex_16.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_LocalGraphProjectionMass_full_a8e202e21e13
import Theorems.hex_b6.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_LocalMultOrd_full_6fe2f373680e
import Theorems.hex_a7.hex_98.Thm_P2M_GroundTheory_Heights__Heights_LocalizationPrimeDVR_full_d24d921c2353
import Theorems.hex_26.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_LogLogCutHess_full_934a33e5d9b2
import Theorems.hex_fe.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_MaDensLeibniz_full_8f6d3980ff0d
import Theorems.hex_ce.hex_43.Thm_P2M_GroundTheory_Heights__Heights_MapDvdDescent_full_7625fad55291
import Theorems.hex_68.hex_80.Thm_P2M_GroundTheory_Heights__Heights_MassFinite_full_d572aa257d97
import Theorems.hex_80.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_full_c65cd628d2cf
import Theorems.hex_e6.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_NormFormDvd_full_59552d6606af
import Theorems.hex_a8.hex_69.Thm_P2M_GroundTheory_Heights__Heights_NormFormEmbeddings_full_d42e7e814149
import Theorems.hex_f0.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_NormFormEval_full_3a43c50fbe41
import Theorems.hex_7d.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_NormOfDividedForm_full_4a20b3b18c41
import Theorems.hex_88.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_NullSmaller_full_3a48c1382c30
import Theorems.hex_bf.hex_87.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_full_a5b1dec7ff9b
import Theorems.hex_de.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_full_335e3b8b1e40
import Theorems.hex_95.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_PointIntegral_full_d08970eec896
import Theorems.hex_00.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_PointSliceMass_full_c77ddb7f72a7
import Theorems.hex_31.hex_41.Thm_P2M_GroundTheory_Heights__Heights_PolySublevel_full_42044cdeea0f
import Theorems.hex_b1.hex_93.Thm_P2M_GroundTheory_Heights__Heights_PosPartIndep_full_472965a653e2
import Theorems.hex_f3.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_PosPartLocal_full_a6c6d4d90013
import Theorems.hex_13.hex_63.Thm_P2M_GroundTheory_Heights__Heights_PosPartSplit_full_1d03f9ed9d28
import Theorems.hex_e8.hex_61.Thm_P2M_GroundTheory_Heights__Heights_PrimeMapFractionRing_full_880827d1fab5
import Theorems.hex_dc.hex_40.Thm_P2M_GroundTheory_Heights__Heights_ProjChowNonzero_full_c488e61f0946
import Theorems.hex_bc.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_ProjDegreeChow_full_28a6010a7444
import Theorems.hex_9e.hex_51.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_full_95d9082050e7
import Theorems.hex_4b.hex_de.Thm_P2M_GroundTheory_Heights__Heights_ProjSecDegree_full_65fa3c9a6003
import Theorems.hex_f1.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_ProjSecDomain_full_f89d3641d6c0
import Theorems.hex_cb.hex_20.Thm_P2M_GroundTheory_Heights__Heights_ProjectionFormula_full_22807f5b4088
import Theorems.hex_df.hex_17.Thm_P2M_GroundTheory_Heights__Heights_SecDegreeGe_full_7b64d7a73ea7
import Theorems.hex_c8.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_SecDegreeLe_full_54ecaf27105d
import Theorems.hex_98.hex_73.Thm_P2M_GroundTheory_Heights__Heights_SecFiniteUnit_full_ba3a73508c46
import Theorems.hex_71.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_SecRankSpecialize_full_0cdcea1861a8
import Theorems.hex_ba.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_SectionDegreeSum_full_b62a0b74c8c2
import Theorems.hex_b2.hex_de.Thm_P2M_GroundTheory_Heights__Heights_SectionHyperplaneAvoid_full_9f9786f378c7
import Theorems.hex_f0.hex_df.Thm_P2M_GroundTheory_Heights__Heights_SectionOrder_full_e01e69ea1ab7
import Theorems.hex_ad.hex_96.Thm_P2M_GroundTheory_Heights__Heights_SheetComass_full_640733269dbc
import Theorems.hex_92.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_SheetLogNormDens_full_8686f330db79
import Theorems.hex_8c.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_SheetOnlyNull_full_6e58a0aceb50
import Theorems.hex_9b.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_full_43903c579fc0
import Theorems.hex_9f.hex_47.Thm_P2M_GroundTheory_Heights__Heights_SlabBound_full_e1889c4f72d5
import Theorems.hex_dd.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_SliceComponents_full_9ce6dc976374
import Theorems.hex_aa.hex_62.Thm_P2M_GroundTheory_Heights__Heights_SliceDim_full_2d0fc582a978
import Theorems.hex_cc.hex_48.Thm_P2M_GroundTheory_Heights__Heights_SliceIdeal_full_f0ebadf816d6
import Theorems.hex_2e.hex_86.Thm_P2M_GroundTheory_Heights__Heights_SliceMatricesOpen_full_798cba9d6843
import Theorems.hex_9e.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_SpecFirstMemIncIdeal_full_7e1c9148f3a2
import Theorems.hex_00.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_SpecFirstNe_full_bb162ec24aff
import Theorems.hex_d5.hex_83.Thm_P2M_GroundTheory_Heights__Heights_StokesOffDiscriminant_full_6e3739a1b03b
import Theorems.hex_60.hex_80.Thm_P2M_GroundTheory_Heights__Heights_TangentGaussMoment_full_d2abfeebaf35
import Theorems.hex_75.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_TubeFormCompare_full_b75e7c81fe83
import Theorems.hex_bd.hex_40.Thm_P2M_GroundTheory_Heights__Heights_VarSlabMeasure_full_7324afeda5fe
import Theorems.hex_15.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_VarietyProjectionMass_full_e0d32e748e52
import Theorems.hex_b8.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_VarietySlabMeasure_full_a64971774e97
import Theorems.hex_b6.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartDomain_full_63404e90a7dd
import Theorems.hex_09.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartPointTrdeg_full_8a979d6af9b6
import Theorems.hex_c8.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartTorsion_full_eff1c51b0103
import Theorems.hex_e5.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowFormHomog_full_65ad1b6457fc
import Theorems.hex_fe.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowFormSectionVertical_full_92368ebdf5f7
import Theorems.hex_fe.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowSecDvd_full_b65f56a48535
import Theorems.hex_c4.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_CodimOnePrimeAvoid_full_4c3c2858927e
import Theorems.hex_53.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Vertical_DerivSpanTrdeg_full_591c58d6b949
import Theorems.hex_a3.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreClosedComponent_full_9b72a19dbb39
import Theorems.hex_ff.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCompDim_full_c1ccb373b3b3
import Theorems.hex_16.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCut_full_53bf62ae21fa
import Theorems.hex_c8.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FiniteOrd_full_de3687cec453
import Theorems.hex_ca.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FreeParAlgIndep_full_92bf8fa880c6
import Theorems.hex_b5.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GaussDVR_full_7bc826b94cd6
import Theorems.hex_37.hex_95.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenChowIrreducible_full_e2edc04f07c1
import Theorems.hex_90.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecDomain_full_aacdd22029c9
import Theorems.hex_47.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecKer_full_af1f18264478
import Theorems.hex_0a.hex_61.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecSeparable_full_42640f2d1767
import Theorems.hex_f0.hex_07.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenericFibreDrop_full_959c0db1119a
import Theorems.hex_cd.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenericFormsKer_full_f082507b04ee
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
import Theorems.hex_fc.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecPointSeparable_full_5619a57be427
import Theorems.hex_c1.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecChart_full_f332b6da53ed
import Theorems.hex_41.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecCompDim_full_3408a2e6d272
import Theorems.hex_47.hex_48.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecFirstNeField_full_7383cad05322
import Theorems.hex_28.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecLength_full_e221885a413a
import Theorems.hex_89.hex_05.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecMax_full_884e12acb501
import Theorems.hex_db.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertSpec_full_3835caba40f9
import Theorems.hex_bf.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertTermEq_full_44bafdd0e674
import Theorems.hex_5e.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_ZeroLocusDimH_full_38717fdcc26c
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Topology ComplexSets
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace IsolatedPointsCountPrime
theorem _root_.solution (hOpen : IsolatedFibreOpenPoly.Statement)
    (hDom : DominantFibreBound.Statement) (hDim : ImageDimLe.Statement) :
    IsolatedPointsCountPrime.Statement := by
  classical
  intro n m P hP Q

  have hKp : (RingHom.ker ((Ideal.Quotient.mkₐ ℂ P).comp (aeval Q))).IsPrime := RingHom.ker_isPrime _
  set K := RingHom.ker ((Ideal.Quotient.mkₐ ℂ P).comp (aeval Q)) with hK
  obtain ⟨d, hd⟩ := IsolatedPointsCountPrime.exists_dim_eq P
  obtain ⟨r, hr⟩ := IsolatedPointsCountPrime.exists_dim_eq K
  have hrd : r ≤ d := by
    have h := hDim n m P Q hP
    rw [← hK, hr, hd] at h
    exact_mod_cast h
  obtain ⟨B, hB⟩ := (GenericProjectionFinite.full m r K hKp hr).2.1
  have hfib := FibreBound.full m r K B hKp hr hB

  set Qm : (Fin n → ℂ) → (Fin m → ℂ) := fun x i => eval x (Q i) with hQm
  have hQZ : ∀ x ∈ zeroSet P, Qm x ∈ zeroSet K := by
    intro x hx f hf
    have hf' : aeval Q f ∈ P := by
      rw [hK, RingHom.mem_ker] at hf
      simpa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] using hf
    rw [← IsolatedPointsCountPrime.eval_aeval]
    exact hx _ hf'
  have hQc : Continuous Qm := continuous_pi fun i => MvPolynomial.continuous_eval _

  set q : Fin r → MvPolynomial (Fin n) ℂ := fun i => aeval Q (linPoly B i) with hq
  have hqe : ∀ x, (fun i => eval x (q i)) = B.mulVec (Qm x) := by
    intro x
    funext i
    simp only [hq, IsolatedPointsCountPrime.eval_aeval, linPoly, map_sum, map_mul, eval_C, eval_X,
      Matrix.mulVec, dotProduct, hQm]

  have step1 : ∀ z x, x ∈ isolatedFibrePts P Q z →
      ∃ W ∈ 𝓝 x, ∀ x' ∈ zeroSet P ∩ W, (∀ i, eval x' (q i) = eval x (q i)) → x' = x := by
    rintro z x ⟨hxP, hxQ, V, hV, hiso⟩
    have hQx : Qm x = z := funext hxQ
    have hfin : (fibre K B (B.mulVec z) \ {z}).Finite := (hfib (B.mulVec z)).2.1.subset Set.sdiff_subset
    have hO : (fibre K B (B.mulVec z) \ {z})ᶜ ∈ 𝓝 (Qm x) := by
      rw [hQx]
      exact hfin.isClosed.compl_mem_nhds fun h => h.2 rfl
    refine ⟨V ∩ Qm ⁻¹' (fibre K B (B.mulVec z) \ {z})ᶜ,
      Filter.inter_mem hV (hQc.continuousAt.preimage_mem_nhds hO), ?_⟩
    rintro x' ⟨hx'P, hx'V, hx'O⟩ hx'q
    refine hiso x' ⟨hx'P, hx'V⟩ fun i => congrFun (?_ : Qm x' = z) i
    have h1 : B.mulVec (Qm x') = B.mulVec z := by
      rw [← hqe, ← hQx, ← hqe]
      funext i
      exact hx'q i
    by_contra hne
    exact hx'O ⟨⟨hQZ x' hx'P, h1⟩, hne⟩
  rcases lt_or_eq_of_le hrd with hlt | rfl
  ·
    refine ⟨0, fun z => ?_⟩
    suffices isolatedFibrePts P Q z = ∅ by simp [this]
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨W, hW, hiso⟩ := step1 z x hx
    set p : Fin d → MvPolynomial (Fin n) ℂ := fun i => if h : (i : ℕ) < r then q ⟨i, h⟩ else 0 with hp
    have hiso' : ∃ W ∈ 𝓝 x, ∀ x' ∈ zeroSet P ∩ W, (∀ i, eval x' (p i) = eval x (p i)) → x' = x :=
      ⟨W, hW, fun x' hx' h => hiso x' hx' fun i => by
        simpa [hp, i.isLt] using h ⟨i, i.isLt.trans hlt⟩⟩
    have himg := hOpen n d P p x hP hd hx.1 hiso' Set.univ Filter.univ_mem
    set px : Fin d → ℂ := fun i => eval x (p i) with hpx
    set j : Fin d := ⟨r, hlt⟩
    have hsub : (fun x' : Fin n → ℂ => fun i => eval x' (p i)) '' (zeroSet P ∩ Set.univ) ⊆
        {w | w j = 0} := by
      rintro _ ⟨y, -, rfl⟩
      simp [hp, j]
    have hc : Continuous fun t : ℂ => Function.update px j t := continuous_const.update j continuous_id
    have h1 : (fun t : ℂ => Function.update px j t) ⁻¹' {w | w j = 0} ∈ 𝓝 (px j) := by
      refine hc.continuousAt.preimage_mem_nhds ?_
      rw [Function.update_eq_self]
      exact Filter.mem_of_superset himg hsub
    have h2 : (fun t : ℂ => Function.update px j t) ⁻¹' {w | w j = 0} ⊆ {0} := by
      intro t ht
      simpa using ht
    exact (infinite_of_mem_nhds (px j) (Filter.mem_of_superset h1 h2)) (Set.finite_singleton 0)
  ·
    have hinj : Function.Injective ((Ideal.Quotient.mkₐ ℂ P).comp (aeval q)) := by
      have hcomp : aeval q = (aeval Q).comp (pullback B) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [hq, pullback]
      intro a b hab
      apply hB.injective
      simp only [projHom, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at hab ⊢
      rw [hcomp, AlgHom.comp_apply, AlgHom.comp_apply, ← map_sub] at hab
      rw [hK, RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hab
    obtain ⟨e, Δ, hΔ, hbound⟩ := hDom n r P q hP hd hinj
    refine ⟨e, fun z => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htc' : t.encard = ((e + 1 : ℕ) : ℕ∞) := by rw [htc]; push_cast; rfl
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc'
    obtain ⟨U, hUo, hUd⟩ := htf.t2_separation
    have hw : ∀ x ∈ t, (fun x' : Fin n → ℂ => fun i => eval x' (q i)) '' (zeroSet P ∩ U x) ∈
        𝓝 (B.mulVec z) := by
      intro x hx
      have hx' := hts hx
      obtain ⟨W, hW, hiso⟩ := step1 z x hx'
      have h := hOpen n r P q x hP hd hx'.1 ⟨W, hW, hiso⟩ (U x) ((hUo x).2.mem_nhds (hUo x).1)
      have e1 : (fun i => eval x (q i)) = B.mulVec z := by
        rw [hqe]
        congr 1
        exact funext hx'.2.1
      rwa [e1] at h
    have hI := (Filter.biInter_mem htf).2 hw
    obtain ⟨w', hw'I, hΔw'⟩ := IsolatedPointsCountPrime.exists_eval_ne_zero hΔ hI
    have hpick : ∀ x ∈ t, ∃ y, y ∈ zeroSet P ∩ U x ∧ (fun i => eval y (q i)) = w' :=
      fun x hx => Set.mem_iInter₂.1 hw'I x hx
    choose! g hg1 hg2 using hpick
    have hinjg : Set.InjOn g t := by
      intro x hx y hy hxy
      by_contra hne
      refine Set.disjoint_left.1 (hUd hx hy hne) (hg1 x hx).2 ?_
      rw [hxy]
      exact (hg1 y hy).2
    have himg : g '' t ⊆ {x | x ∈ zeroSet P ∧ ∀ i, eval x (q i) = w' i} := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(hg1 x hx).1, fun i => congrFun (hg2 x hx) i⟩
    have hle := (Set.encard_le_encard himg).trans (hbound w' hΔw')
    rw [hinjg.encard_image, htc'] at hle
    have hle' : e + 1 ≤ e := by exact_mod_cast hle
    omega
end IsolatedPointsCountPrime
end GroundTheory.Heights₂.Heights

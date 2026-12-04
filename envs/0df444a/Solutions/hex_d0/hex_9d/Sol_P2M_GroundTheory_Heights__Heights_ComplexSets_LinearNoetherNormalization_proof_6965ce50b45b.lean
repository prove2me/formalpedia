-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ComplexSets_LinearNoetherNormalization_proof_6965ce50b45b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:07:49.772751+00:00
-- url     : https://prove2.me/submissions/27e15d15-7ac3-4ca7-9d39-f204115c9ca2

import Mathlib
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Theorems.hex_03.hex_32.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_LinearNoetherNormalization_ringKrullDim_quotient_le_470cd1a3686a
import Theorems.hex_6d.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_LinearNoetherNormalization_exists_nat_of_le_2ecd80c6f36a
import Theorems.hex_08.hex_55.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_LinearNoetherNormalization_exists_monic_of_prefix_49dffcfb16a8
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ComplexSets
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights.ComplexSets
namespace LinearNoetherNormalization
theorem _root_.solution : LinearNoetherNormalization.Statement := by
  classical
  intro n d J hJ

  have hdim : ∀ P ∈ J.minimalPrimes, ∃ e : ℕ, e ≤ d ∧
      ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = e := by
    intro P hP
    have : P.IsPrime := hP.1.1
    refine LinearNoetherNormalization.exists_nat_of_le ringKrullDim_nonneg_of_nontrivial ?_
    rw [← hJ]
    exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hP.1.2)
      (Ideal.Quotient.factor_surjective hP.1.2)

  have htop : ∃ P ∈ J.minimalPrimes, ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = d := by
    by_contra hne
    push Not at hne
    rcases d with _ | d'
    · have hJt : J ≠ ⊤ := by
        rintro rfl
        have : Subsingleton (MvPolynomial (Fin n) ℂ ⧸ (⊤ : Ideal (MvPolynomial (Fin n) ℂ))) :=
          Ideal.Quotient.subsingleton_iff.mpr rfl
        rw [ringKrullDim_eq_bot_of_subsingleton] at hJ
        simp at hJ
      obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJt
      obtain ⟨P, hP, -⟩ := Ideal.exists_minimalPrimes_le (J := M) hJM
      obtain ⟨e, he, he'⟩ := hdim P hP
      exact hne P hP (by rw [he', Nat.le_zero.mp he])
    · have hle := LinearNoetherNormalization.ringKrullDim_quotient_le J (d' : WithBot ℕ∞)
        (fun P hP => by
          obtain ⟨e, he, he'⟩ := hdim P hP
          have hne' : e ≠ d' + 1 := fun h => hne P hP (by rw [he', h])
          rw [he']
          exact_mod_cast (by omega : e ≤ d'))
      rw [hJ] at hle
      exact absurd hle (by norm_cast; omega)
  obtain ⟨P₀, hP₀, hP₀d⟩ := htop
  have hP₀p : P₀.IsPrime := hP₀.1.1
  obtain ⟨W₀, ⟨S₀, rfl⟩, ⟨A₀, p₀, hp₀S, hp₀⟩, hW₀⟩ :=
    FiniteProjectionsContainOpen.full n d P₀ hP₀p hP₀d
  have hp₀0 : p₀ ≠ 0 := fun h => hp₀ (by rw [h, map_zero])

  have hq : ∀ P ∈ J.minimalPrimes, ∃ q : MvPolynomial (Fin d × Fin n) ℂ, q ≠ 0 ∧
      ∀ A : Matrix (Fin d) (Fin n) ℂ, eval (fun ij : Fin d × Fin n => A ij.1 ij.2) q ≠ 0 →
        ∀ j, ∃ f : Polynomial (MvPolynomial (Fin d) ℂ), f.Monic ∧
          f.eval₂ (pullback A).toRingHom (X j) ∈ P := by
    intro P hP
    have : P.IsPrime := hP.1.1
    obtain ⟨e, he, hPe⟩ := hdim P hP
    obtain ⟨W, ⟨S, rfl⟩, ⟨B, p, hpS, hp⟩, hW⟩ := FiniteProjectionsContainOpen.full n e P this hPe
    refine ⟨rename (Prod.map (Fin.castLE he) id) p, fun h0 => ?_, fun A hA j => ?_⟩
    · apply hp
      rw [rename_injective _ ((Fin.castLE_injective he).prodMap Function.injective_id)
        (h0.trans (map_zero _).symm), map_zero]
    · rw [eval_rename] at hA
      exact LinearNoetherNormalization.exists_monic_of_prefix he A P (hW ⟨p, hpS, hA⟩) j
  choose! q hq0 hqA using hq
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) ℂ) J
  have hQ : p₀ * ∏ P ∈ hfin.toFinset, q P ≠ 0 :=
    mul_ne_zero hp₀0 (Finset.prod_ne_zero_iff.mpr fun P hP => hq0 P (hfin.mem_toFinset.mp hP))

  obtain ⟨x, hx⟩ : ∃ x, eval x (p₀ * ∏ P ∈ hfin.toFinset, q P) ≠ 0 := by
    by_contra! h
    exact hQ (MvPolynomial.funext fun x => by rw [h x, map_zero])
  let A : Matrix (Fin d) (Fin n) ℂ := Matrix.of fun i j => x (i, j)
  have hxA : (fun ij : Fin d × Fin n => A ij.1 ij.2) = x := rfl
  rw [← hxA, map_mul, map_prod] at hx
  have hall := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx)
  have hA₀ : IsFiniteProjection P₀ A := hW₀ ⟨p₀, hp₀S, left_ne_zero_of_mul hx⟩

  have hint : ∀ j, (projHom J A).toRingHom.IsIntegralElem (Ideal.Quotient.mk J (X j)) := by
    intro j
    have hf : ∀ P ∈ J.minimalPrimes, ∃ f : Polynomial (MvPolynomial (Fin d) ℂ), f.Monic ∧
        f.eval₂ (pullback A).toRingHom (X j) ∈ P :=
      fun P hP => hqA P hP A (hall P (hfin.mem_toFinset.mpr hP)) j
    choose! f hfm hfP using hf
    have hFm : (∏ P ∈ hfin.toFinset, f P).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun P hP => hfm P (hfin.mem_toFinset.mp hP)
    have hFrad : (∏ P ∈ hfin.toFinset, f P).eval₂ (pullback A).toRingHom (X j) ∈ J.radical := by
      rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
      intro P hP
      rw [show (∏ P ∈ hfin.toFinset, f P).eval₂ (pullback A).toRingHom (X j) =
          ∏ P ∈ hfin.toFinset, (f P).eval₂ (pullback A).toRingHom (X j) from
        map_prod (Polynomial.eval₂RingHom (pullback A).toRingHom (X j)) _ _]
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem
        (fun P => (f P).eval₂ (pullback A).toRingHom (X j)) (hfin.mem_toFinset.mpr hP)
      rw [hc]
      exact Ideal.mul_mem_right c P (hfP P hP)
    obtain ⟨m, hm⟩ := hFrad
    refine ⟨(∏ P ∈ hfin.toFinset, f P) ^ m, hFm.pow m, ?_⟩
    rw [← Polynomial.eval₂_pow, ← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂] at hm
    exact hm
  refine ⟨A, fun a b hab => hA₀.injective ?_, ?_⟩
  · have hfac : ∀ c, projHom P₀ A c = Ideal.Quotient.factor hP₀.1.2 (projHom J A c) :=
      fun c => (Ideal.Quotient.factor_mk hP₀.1.2 _).symm
    rw [hfac, hfac, hab]
  · have hI : (projHom J A).toRingHom.IsIntegral := by
      intro y
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      induction p using MvPolynomial.induction_on with
      | C a =>
        have : Ideal.Quotient.mk J (C a) = (projHom J A).toRingHom (C a) := by
          simp [projHom, pullback]
          rfl
        rw [this]
        exact (projHom J A).toRingHom.isIntegralElem_map
      | add p q hp hq => rw [map_add]; exact RingHom.IsIntegralElem.add _ hp hq
      | mul_X p i hp => rw [map_mul]; exact RingHom.IsIntegralElem.mul _ hp (hint i)
    refine hI.to_finite ?_
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial (Fin d) ℂ))
    rw [show (projHom J A).toRingHom.comp (algebraMap ℂ (MvPolynomial (Fin d) ℂ)) =
      algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ J) from (projHom J A).comp_algebraMap]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
end LinearNoetherNormalization
end GroundTheory.Heights₂.Heights.ComplexSets

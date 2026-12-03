-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Mix.term_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:33:19.035007+00:00
-- url     : https://prove2.me/submissions/e7011a57-cf01-40ed-8f8e-58dd0e3ad947

import Mathlib
import Definitions.hex_66.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitTTop
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Definitions.hex_d1.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHoloInjDerivInj
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_eb.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjSmoothAlong
import Definitions.hex_5c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionOfPotentialOnModelStatement
import Definitions.hex_91.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalOrbitChartStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_5f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2Statement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_99.hex_87.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogRatio
import Definitions.hex_d2.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionNumberTelescopingStatement
import Definitions.hex_50.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightUniformOnCompactStatement
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PshDoublePositivePotentialStatement
import Definitions.hex_36.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeMetricFormulaStatement
import Definitions.hex_5f.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionVerticalFactorStatement
import Definitions.hex_29.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralLimitOnModelStatement
import Definitions.hex_ae.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TopMixedLimitOfResolution
import Theorems.hex_fa.hex_c3.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Giv_Mix_tendstoUniformlyOn_const__50546e2473a5
import Theorems.hex_69.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Mix_regWeight_bound
import Theorems.hex_9d.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Mix_reg_rel
import Theorems.hex_b0.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_ReHolAt_sub
import Theorems.hex_57.hex_55.Thm_GlobalTheory_T_mixed_integral_limit_on_model
import Theorems.hex_c4.hex_ff.Thm_GlobalTheory_T_psh_double_positive_potential
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_T_regular_chart_data_properties
import Theorems.hex_a0.hex_ed.Thm_GlobalTheory_T_regularized_hodge_metric_formula
import Theorems.hex_6a.hex_6c.Thm_GlobalTheory_T_regularized_weight_tendsto_C2
import Theorems.hex_5a.hex_01.Thm_GlobalTheory_T_regularized_weight_uniform_on_compact
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_e4.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_AnalyticDerivBound_proof_c4dc9482a97a
import Theorems.hex_c6.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_AgreementOnBase_proof_f087b8a0d83e
import Theorems.hex_da.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ArgumentConvergenceC2_proof_4a6c20ab161b
import Theorems.hex_95.hex_76.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdCocycle_proof_1939a6401901
import Theorems.hex_c0.hex_91.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdComparison_proof_c1db31e08c0c
import Theorems.hex_b1.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdDivides_proof_c0e4ba8a6a3b
import Theorems.hex_13.hex_34.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdEqHolo_proof_c4d675f29157
import Theorems.hex_db.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdMetric_proof_d67afcc0edb7
import Theorems.hex_8d.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdNormCont_proof_24f6a2158d7b
import Theorems.hex_e0.hex_67.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdPartition_proof_adb190f953a3
import Theorems.hex_03.hex_53.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdSectionProps_proof_3b84eaaf128f
import Theorems.hex_fc.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdTransition_proof_448825b219c5
import Theorems.hex_fd.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdWeight_proof_238f97819502
import Theorems.hex_fd.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BddOnInner_proof_bd9bc93a40cd
import Theorems.hex_e2.hex_33.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BoundingKaehler_proof_d930c8e4e1f9
import Theorems.hex_ba.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_proof_0c8fb9e5ac31
import Theorems.hex_33.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ChartCont_proof_6c6a36e601a3
import Theorems.hex_24.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_CoefficientLimit_proof_089fa98b051a
import Theorems.hex_05.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceRate_proof_cb615c5b80b4
import Theorems.hex_fc.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceSigned_proof_f96141aa57a0
import Theorems.hex_bd.hex_da.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Convergence_proof_691af8b7568f
import Theorems.hex_ba.hex_88.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_CoordDivDivisible_proof_b38c10e5f4e0
import Theorems.hex_44.hex_13.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_proof_760188f596ab
import Theorems.hex_dd.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergyStep_proof_a673b9071a38
import Theorems.hex_33.hex_37.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergySum_proof_8c8ac0b7b261
import Theorems.hex_ba.hex_56.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GluedLocal_proof_1f9a6e3b0adb
import Theorems.hex_e9.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_proof_7944c6e6857e
import Theorems.hex_23.hex_78.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_proof_677063f20d22
import Theorems.hex_ea.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassStep_proof_df79366f62ba
import Theorems.hex_f2.hex_41.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassZero_proof_49a86321ab0c
import Theorems.hex_2e.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_HyperplaneDivisible_proof_ecafc15bc32a
import Theorems.hex_87.hex_64.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_IndicatorSmooth_proof_61ec985811eb
import Theorems.hex_d2.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_KaehlerBound_proof_2363d5ba854f
import Theorems.hex_40.hex_73.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaEEnergy_proof_2beeb7265b6f
import Theorems.hex_6d.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaEScale_proof_d168d9ba0178
import Theorems.hex_fc.hex_64.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETailLog_proof_94fe24983c2c
import Theorems.hex_b1.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETailMass_proof_72174bf87da1
import Theorems.hex_d8.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETruncMass_proof_8e474d5f0b00
import Theorems.hex_a6.hex_86.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETruncTail_proof_c044bae51908
import Theorems.hex_ad.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETrunc_proof_5212c3b3aba7
import Theorems.hex_45.hex_af.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaEWeight_proof_3971fc7b5784
import Theorems.hex_92.hex_76.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LinearWeights_proof_f4b36411ee7f
import Theorems.hex_24.hex_66.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListMonoDens_proof_9a701aa400ac
import Theorems.hex_eb.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListMonoRaise_proof_be7c24407282
import Theorems.hex_d1.hex_26.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListMono_proof_5d9fed4503cb
import Theorems.hex_49.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListProductMass_proof_daec4b32ad5d
import Theorems.hex_af.hex_94.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListTailLogSmooth_proof_fb4ea2d2fb1f
import Theorems.hex_90.hex_90.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListTailLog_proof_0a958d35ec83
import Theorems.hex_66.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LocDensContOnOpen_proof_af105f7e9a66
import Theorems.hex_f5.hex_57.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LogNormHolo_proof_643c939e1b41
import Theorems.hex_85.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LogNormSecIntegrable_proof_371e8573084f
import Theorems.hex_0c.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_MIntMonoOfDensLe_proof_e24f26440b1e
import Theorems.hex_7d.hex_15.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_MIntegrableOfDensLe_proof_a4ac331657bb
import Theorems.hex_d1.hex_69.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_NormSqSmooth_proof_cc9bd976bb33
import Theorems.hex_f5.hex_db.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_PolynomialInWeights_proof_a5f6052fbb41
import Theorems.hex_8f.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ProductBounds_proof_6585fccd35e0
import Theorems.hex_ff.hex_08.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_PropertyF_proof_b406e2a1545b
import Theorems.hex_e2.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegRCont_proof_93931a289ddd
import Theorems.hex_03.hex_59.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegSection_proof_404a69e555fe
import Theorems.hex_02.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegYoDense_proof_80c89e6be72f
import Theorems.hex_b8.hex_74.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularisedMonotone_proof_5ddbb8bc7102
import Theorems.hex_95.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularizedMaxConvergenceC2_proof_f4030eb08b08
import Theorems.hex_ea.hex_19.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_proof_6ba6312758e1
import Theorems.hex_6c.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemPullback_proof_4482fdd949f5
import Theorems.hex_5e.hex_27.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailBound_proof_a533f54de78b
import Theorems.hex_b8.hex_76.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_proof_a186afd20113
import Theorems.hex_89.hex_62.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailShift_proof_4face5c3e8e3
import Theorems.hex_6a.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TelescopingFamily_proof_620a6ef5de6f
import Theorems.hex_f9.hex_29.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Telescoping_proof_3d108e34d8f5
import Theorems.hex_70.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_UniformIntegrability_proof_c7184929e6f3
import Theorems.hex_4f.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_proof_048721d1c844
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_3f.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_ChartBounds_proof_40793fde9b4d
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_50.hex_83.Thm_P2M_GroundTheory_Heights__Heights_DualCurvePoint_proof_d87a098d5be3
import Theorems.hex_aa.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_GramEntryDeriv_proof_6d21669f8b15
import Theorems.hex_8e.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_proof_0b345c655c4f
import Theorems.hex_ed.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_proof_6391c2b346d6
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_0c.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombExpand_proof_7b99b1a66983
import Theorems.hex_59.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_proof_fca2b6edb28d
import Theorems.hex_31.hex_93.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_AnalyticImplicitChart_proof_243fc403b1d4
import Theorems.hex_7e.hex_92.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_CriticalFlatNotInjective_proof_f80efec1da54
import Theorems.hex_4d.hex_81.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_GermFiniteProjection_proof_717bd219ddcc
import Theorems.hex_da.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_HolomorphicKernelFibre_proof_df2bd597bf1a
import Theorems.hex_f7.hex_64.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_InjectiveHolomorphicInverse_proof_0b742c511c74
import Theorems.hex_0a.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_InjectiveHolomorphicJacobianNeZero_proof_bcf6e9d8a02c
import Theorems.hex_5e.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_RegularLocusDense_proof_ee86a3a1f765
import Theorems.hex_61.hex_82.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_proof_8dd34c3fa381
import Theorems.hex_ff.hex_39.Thm_P2M_GroundTheory_Heights__Heights_InjectiveHolomorphicDerivNeZero_proof_0e516cf86a2c
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_6f.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFHoriz_proof_6881e5826e1b
import Theorems.hex_b4.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjLineFlag_proof_0ad55c9298fb
import Theorems.hex_6c.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_InvEntryBound_proof_a14a7dfcd888
import Theorems.hex_06.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_InvEntryDeriv_proof_53682d2e3ca1
import Theorems.hex_7d.hex_81.Thm_P2M_GroundTheory_Heights__Heights_LogDetGramDeriv_proof_744363b5faa9
import Theorems.hex_e1.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ChartVelLift_proof_48feee9bc282
import Theorems.hex_b9.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsPotLaplacian_proof_8f110261dda5
import Theorems.hex_03.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_proof_2515a286e059
import Theorems.hex_83.hex_78.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HoloInjDerivInj_proof_d7bf23f101fa
import Theorems.hex_46.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_InvDerivDecay_proof_df326dbb8b19
import Theorems.hex_c2.hex_98.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianDecayZero_proof_0954bde49798
import Theorems.hex_28.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianLogGrowth_proof_9994d7304fbb
import Theorems.hex_4f.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LevelSetLocalInj_proof_13d254e38b83
import Theorems.hex_ab.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreFinite_proof_fae1541c7fe7
import Theorems.hex_91.hex_75.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_proof_93d8103c37be
import Theorems.hex_1c.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuSheetLeviNonneg_proof_30139c7232ad
import Theorems.hex_54.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarSmooth_proof_39e3e5480b1a
import Theorems.hex_0c.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjHoloLocal_proof_f76c2727c02a
import Theorems.hex_23.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjLineAmple_proof_144eb0aa8e30
import Theorems.hex_ac.hex_03.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjSmoothAlong_proof_6f90536cce0a
import Theorems.hex_6f.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PushDown_proof_4c1d2e47dc3b
import Theorems.hex_11.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesLimitTTop_proof_ad869f075608
import Theorems.hex_54.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_proof_bb0a75628da6
import Theorems.hex_61.hex_05.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_proof_98f7e1cbdfbe
import Theorems.hex_a4.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_proof_c2870cc35169
import Theorems.hex_9e.hex_62.Thm_P2M_GroundTheory_Heights__Heights_MatrixDetDeriv_proof_956b2a556dd4
import Theorems.hex_5c.hex_93.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChartReg_proof_de2a4fa6e61a
import Theorems.hex_9a.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_RefChartDisc_proof_bc53e692a075
import Theorems.hex_12.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_GenericFibreDim_proof_78a7cae5f150
import Theorems.hex_02.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_OneBlockPoints_proof_635331ed52de
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_c9.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedRegularisation_proof_73a4e2c90db9
import Theorems.hex_ce.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_Regular_ChartComparison_proof_cb37c5d74969
import Theorems.hex_18.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Regular_ChartMollifiedBounds_proof_26ceefebb180
import Theorems.hex_90.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Regular_CutoffsExist_proof_f4ff773d4377
import Theorems.hex_c1.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Regular_ExpQuadMonomial_proof_22b86a7bc476
import Theorems.hex_f5.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Regular_GlueRegularised_proof_be8bfe7e35e8
import Theorems.hex_33.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Regular_HodgeDerivative_proof_27abaefb27c3
import Theorems.hex_f7.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_Regular_ImTauBounds_proof_397d8edaeedc
import Theorems.hex_6a.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Regular_KernelPositive_proof_687b7bbd009c
import Theorems.hex_e7.hex_98.Thm_P2M_GroundTheory_Heights__Heights_Regular_LogLogRegularisation_proof_3bd5ae614b76
import Theorems.hex_ae.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Regular_MollifiedLowerBound_proof_5068d8d26e40
import Theorems.hex_13.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Regular_PolyMaxLowerBound_proof_6d4135254189
import Theorems.hex_66.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Regular_PolyMaxOscillation_proof_a78a3cff7a91
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4
import Theorems.hex_19.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_Regular_Tau0Holomorphic_proof_f5a6b6c21e9e
import Theorems.hex_20.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_Regular_TruncPsh_proof_d6e40ba6d28d
import Theorems.hex_f7.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_Regular_TruncTransfer_proof_7e8a7e57ed7a
import Theorems.hex_ac.hex_49.Thm_P2M_GroundTheory_Heights__Heights_Telescope_proof_1fa19b0518b8
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Giv.Mix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.Mix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
namespace GlobalTheory.CompanionTheory.Ar.Giv.Mix
theorem _root_.solution (X : ComponentSetting D O Lt) (B : ℕ) (Θ : LocPot X.M.Xc) (C₁ t₀ : ℝ) (k i : ℕ)
    (hΘ : IsPotential X.M.atlas Θ) (hΘp : IsPosPot X.M.atlas Θ)
    (hrel : ∀ x, ∀ y₀ ∈ Θ.U x ∩ Set.univ, ∃ U : Set X.M.Xc, IsOpen U ∧ y₀ ∈ U ∧ U ⊆ Θ.U x ∩ Set.univ ∧
      ∃ s : X.M.Xc → (Σ k, ι k) → ℂ, (∀ y' ∈ U, s y' ∈ mcPts (mCoordIdeal D.y) ∧ X.M.proj (s y') = y') ∧
        (∀ p, X.M.atlas.HoloOn U fun y' => s y' p) ∧ ∃ G : X.M.Xc → ℂ, X.M.atlas.HoloOn U G ∧
          ∀ y' ∈ U, Θ.φ x y' - (fun z => Real.log (D.A'.h z)) (s y') = (G y').re)
    (hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), GoodAt X B Θ C₁ t) (h₀ : GoodAt X B Θ C₁ t₀) :
    ∃ l : ℝ, Tendsto (fun t => ptsIntegral (mCoordIdeal D.y)
      (pot (mixWord (n := D.n) (muReg X.H X.S B t) (muReg X.H X.S B t₀) D.A' k i))
      (logRatio (muReg X.H X.S B t) (muReg X.H X.S B t₀))) (𝓝[>] 0) (𝓝 l) := by
  classical
  set R := X.S.R with hR
  set φ := X.S.regWeight with hφ
  set b := |C₁| + |R.Clog| with hb
  have hb0 : 0 ≤ b := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hrpos : ∀ x ∈ R.Yo, 0 ≤ Real.log (R.r x) := fun x hx => Real.log_nonneg (R.one_le_r x hx)
  have hth : IsPotential X.M.atlas R.th := R.th_pot
  let Pp : Fin D.n → LocPot X.M.Xc := fun j => if (j : ℕ) < i ∨ (j : ℕ) + 1 < k then R.th else Θ
  let f : Fin D.n → X.M.Xc → ℝ := fun j =>
    if (j : ℕ) < i then R.ph else if (j : ℕ) + 1 < k then φ t₀ else fun _ => 0
  let fT : Fin D.n → ℝ → X.M.Xc → ℝ := fun j t =>
    if (j : ℕ) < i then φ t else if (j : ℕ) + 1 < k then φ t₀ else fun _ => 0
  have hcases : ∀ j : Fin D.n, ((j : ℕ) < i ∧ Pp j = R.th ∧ f j = R.ph ∧ ∀ t, fT j t = φ t) ∨
      (¬ (j : ℕ) < i ∧ (j : ℕ) + 1 < k ∧ Pp j = R.th ∧ f j = φ t₀ ∧ ∀ t, fT j t = φ t₀) ∨
      (¬ (j : ℕ) < i ∧ ¬ (j : ℕ) + 1 < k ∧ Pp j = Θ ∧ f j = (fun _ => 0) ∧ ∀ t, fT j t = fun _ => 0) := by
    intro j
    by_cases h1 : (j : ℕ) < i
    · exact Or.inl ⟨h1, by simp [Pp, h1], by simp [f, h1], fun t => by simp [fT, h1]⟩
    · by_cases h2 : (j : ℕ) + 1 < k
      · exact Or.inr (Or.inl ⟨h1, h2, by simp [Pp, h2], by simp [f, h1, h2], fun t => by simp [fT, h1, h2]⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, by simp [Pp, h1, h2], by simp [f, h1, h2], fun t => by simp [fT, h1, h2]⟩)
  have hbd' : ∀ x ∈ R.Yo, ∀ v, R.ph x ≤ v → v ≤ C₁ → |v| ≤ b + b * Real.log (R.r x) :=
    fun x hx v h1 h2 => regWeight_bound X hx h1 h2
  have hbd : ∀ x ∈ R.Yo, ∀ v, R.ph x ≤ v → v ≤ C₁ → |v| ≤ 2 * b + 2 * b * Real.log (R.r x) ∧ v ≤ 2 * b := by
    intro x hx v h1 h2
    have h3 := hbd' x hx v h1 h2
    have h4 := mul_nonneg hb0 (hrpos x hx)
    have h5 : C₁ ≤ b := (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
    constructor <;> nlinarith
  have hsm0 : X.M.atlas.Smooth (fun _ : X.M.Xc => (0 : ℝ)) := fun _ => contDiffOn_const
  have hYo : IsOpen R.Yo := (GlobalTheory.T.regular_chart_data_properties D.n X.M.Xc X.M.atlas R).1
  refine GlobalTheory.T.mixed_integral_limit_on_model K ι (mCoordIdeal D.y) D.n X.M R Θ Pp f fT (fun x => φ t₀ x - R.ph x)
    (fun t x => φ t₀ x - φ t x) (2 * b)
    (fun t => mixWord (n := D.n) (muReg X.H X.S B t) (muReg X.H X.S B t₀) D.A' k i)
    (fun t => logRatio (muReg X.H X.S B t) (muReg X.H X.S B t₀)) D.arith hΘ hΘp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j
    rcases hcases j with ⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ <;> rw [h]
    · exact hth
    · exact hth
    · exact hΘ
  · intro j
    rcases hcases j with ⟨-, -, h, -⟩ | ⟨-, -, -, h, -⟩ | ⟨-, -, -, h, -⟩ <;> rw [h]
    · exact R.ph_smooth
    · exact fun c => (h₀.2.1 c).mono (fun y hy => ⟨hy.1, Set.mem_univ _⟩)
    · exact fun c => contDiffOn_const
  · filter_upwards [hev] with t ht j
    rcases hcases j with ⟨-, hP, -, hT⟩ | ⟨-, -, hP, -, hT⟩ | ⟨-, -, hP, -, hT⟩ <;> rw [hP, hT t]
    · exact ⟨ht.2.1, ht.2.2.2, fun x hx => hbd x hx _ (ht.2.2.1 x hx).1 (ht.2.2.1 x hx).2⟩
    · exact ⟨h₀.2.1, h₀.2.2.2, fun x hx => hbd x hx _ (h₀.2.2.1 x hx).1 (h₀.2.2.1 x hx).2⟩
    · refine ⟨hsm0, GlobalTheory.T.psh_double_positive_potential _ _ _ _ hΘ hΘp, fun x hx => ?_⟩
      have := hrpos x hx
      have h2 : 0 ≤ b * Real.log (R.r x) := mul_nonneg hb0 this
      simp only [abs_zero]
      constructor <;> nlinarith
  · intro j c K' hK' hc
    rcases hcases j with ⟨-, -, hf, hT⟩ | ⟨-, -, -, hf, hT⟩ | ⟨-, -, -, hf, hT⟩ <;> simp only [hT, hf]
    · exact GlobalTheory.T.regularized_weight_tendsto_C2 K ι (mCoordIdeal D.y) D.n X.M D.Xo (muLine X.H) X.S X.S_tied c K' hK' hc
    · exact ⟨tendstoUniformlyOn_const' _ _, tendstoUniformlyOn_const' _ _, tendstoUniformlyOn_const' _ _⟩
    · exact ⟨tendstoUniformlyOn_const' _ _, tendstoUniformlyOn_const' _ _, tendstoUniformlyOn_const' _ _⟩
  · filter_upwards [hev] with t ht
    refine ⟨fun c => (h₀.2.1 c).sub (ht.2.1 c), fun x hx => ?_⟩
    have h1 := hbd' x hx _ (h₀.2.2.1 x hx).1 (h₀.2.2.1 x hx).2
    have h2 := hbd' x hx _ (ht.2.2.1 x hx).1 (ht.2.2.1 x hx).2
    have h3 := abs_sub (φ t₀ x) (φ t x)
    nlinarith
  · intro K' hK' hc
    have hU := GlobalTheory.T.regularized_weight_uniform_on_compact K ι (mCoordIdeal D.y) D.n X.M D.Xo (muLine X.H) X.S X.S_tied K' hK' hc
    rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
    intro ε hε
    filter_upwards [hU ε hε] with t ht x hx
    show dist (φ t₀ x - R.ph x) (φ t₀ x - φ t x) < ε
    rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, ← Real.dist_eq]
    exact ht x hx
  · filter_upwards [hev] with t ht j x y₀ hy
    rcases hcases j with ⟨h1, hP, -, hT⟩ | ⟨h1, h2, hP, -, hT⟩ | ⟨h1, h2, hP, -, hT⟩
    · have hw : mixWord (n := D.n) (muReg X.H X.S B t) (muReg X.H X.S B t₀) D.A' k i j = muReg X.H X.S B t := by
        simp [mixWord, h1]
      simp only [hP, hT, hw] at hy ⊢
      exact reg_rel X B t x y₀ hy
    · have hw : mixWord (n := D.n) (muReg X.H X.S B t) (muReg X.H X.S B t₀) D.A' k i j = muReg X.H X.S B t₀ := by
        simp [mixWord, h1, h2]
      simp only [hP, hT, hw] at hy ⊢
      exact reg_rel X B t₀ x y₀ hy
    · have hw : mixWord (n := D.n) (muReg X.H X.S B t) (muReg X.H X.S B t₀) D.A' k i j = D.A' := by
        simp [mixWord, h1, h2]
      simp only [hP, hT, hw] at hy ⊢
      obtain ⟨U, hU, hyU, hsub, s, hs, hh, G, hG, hrelG⟩ := hrel x y₀ ⟨hy.1.1, trivial⟩
      refine ⟨U, hU, hyU, fun y hy' => ⟨⟨(hsub hy').1, trivial⟩, trivial⟩, s, hs, hh, G, hG, fun y' hy' => ?_⟩
      have := hrelG y' hy'
      show Θ.φ x y' + 0 - _ = _
      simpa using this
  · filter_upwards with t z hz
    have hvp : ∀ u : ℝ, 0 < ∏ p ∈ D.SB B, D.vertFactor p z := fun _ =>
      Finset.prod_pos fun p hp => VertFactorPos.proof II Ψ K ι Ω E D p (Finset.mem_filter.1 hp).1 z hz
    have hlog : ∀ u : ℝ, Real.log ((muReg X.H X.S B u).h z) = Real.log (X.S.ref.h z) + φ u (X.M.proj z) +
        Real.log (∏ p ∈ D.SB B, D.vertFactor p z) := by
      intro u
      rw [GlobalTheory.T.regularized_hodge_metric_formula II Ψ K ι Ω E D O Lt X B u z hz, Real.log_mul (mul_pos (X.S.ref.pos z hz.1) (Real.exp_pos _)).ne'
        (hvp 0).ne', Real.log_mul (X.S.ref.pos z hz.1).ne' (Real.exp_pos _).ne', Real.log_exp]
    unfold logRatio
    rw [if_pos hz.1, hlog, hlog]
    ring
end GlobalTheory.CompanionTheory.Ar.Giv.Mix

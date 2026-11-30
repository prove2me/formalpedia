-- Prove2me | solution 1 for Kyprianou.Ch02.chapterTwoMainResultsV5
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-23T11:49:15.426018+00:00
-- url     : https://prove2.me/submissions/98dd369a-068a-407a-b2cc-054920472601

import Mathlib
import Theorems.hex_1d.hex_e3.Thm_Kyprianou_poissonRandomMeasureExists
import Theorems.hex_35.hex_42.Thm_Kyprianou_poissonRandomMeasureSupportCountable
import Theorems.hex_55.hex_26.Thm_Kyprianou_poissonRandomMeasureIntegralLaws
import Theorems.hex_5c.hex_06.Thm_Kyprianou_largeJumpProcessLevy
import Theorems.hex_75.hex_b7.Thm_Kyprianou_sumOfIndependentLevyProcesses
import Theorems.hex_7e.hex_5a.Thm_Kyprianou_compensatedBandIsL2MartingaleCorrected
import Theorems.hex_23.hex_3e.Thm_Kyprianou_smallJumpLimitCadlagCorrected
import Theorems.hex_df.hex_ab.Thm_Kyprianou_levyItoDecompositionCorrected
import Theorems.hex_8f.hex_6e.Thm_Kyprianou_boundedVariationCriterionCh02
import Theorems.hex_16.hex_24.Thm_Kyprianou_compoundPoissonDriftPathCriterionCh02V3
import Theorems.hex_e1.hex_30.Thm_Kyprianou_independentSubordinationCh02V3
import Theorems.hex_e4.hex_43.Thm_Kyprianou_subordinatorCriterionCh02V3
import Theorems.hex_ac.hex_c8.Thm_Kyprianou_markedCompoundPoissonRandomMeasureCh02V5
import Theorems.hex_60.hex_8b.Thm_Kyprianou_poissonRandomMeasureExistsGenericCh02V3
import Theorems.hex_68.hex_30.Thm_Kyprianou_poissonRestrictionAndIndependenceCh02V3
import Theorems.hex_38.hex_df.Thm_Kyprianou_finiteRegionPoissonIntegralCh02V3
import Theorems.hex_4e.hex_bd.Thm_Kyprianou_compensatedGeneralRegionMartingaleCh02V3
import Theorems.hex_20.hex_04.Thm_Kyprianou_exercise2_1_AllPartsCh02V3
import Theorems.hex_a1.hex_90.Thm_Kyprianou_exercise2_3_AllPartsCh02V3
import Theorems.hex_14.hex_55.Thm_Kyprianou_exercise2_4_AllPartsCh02V3
import Theorems.hex_2d.hex_77.Thm_Kyprianou_exercise2_6_AllPartsCh02V3
import Theorems.hex_e7.hex_c9.Thm_Kyprianou_exercise2_8_AllPartsCh02V3
import Theorems.hex_f0.hex_29.Thm_Kyprianou_exercise2_11_AllPartsCh02V3
import Theorems.hex_29.hex_a3.Thm_Kyprianou_exercise2_2_AllPartsCh02V4
import Theorems.hex_38.hex_e6.Thm_Kyprianou_exercise2_7_AllPartsCh02V3
import Theorems.hex_37.hex_5c.Thm_Kyprianou_exercise2_10_AllPartsCh02V3
import Theorems.hex_1e.hex_11.Thm_Kyprianou_exercise2_5_AllPartsCh02V3
import Theorems.hex_85.hex_fd.Thm_Kyprianou_exercise2_9_AllPartsCh02V4
import Theorems.hex_b8.hex_9f.Thm_Kyprianou_exercise2_12_AllPartsCh02V4
import Theorems.hex_8f.hex_65.Thm_Kyprianou_poissonRandomMeasureSupportGenericMeasurableSingletons
import Definitions.hex_cf.hex_a4.Def_Kyprianou_Ch02_ChapterCertificationV2
import Definitions.hex_7e.hex_45.Def_Kyprianou_Ch02_ChapterCertificationV5
open MeasureTheory ProbabilityTheory Kyprianou
set_option autoImplicit false

theorem solution :
    Kyprianou.Ch02.certificateV2_poissonRandomMeasureExists ∧
    Kyprianou.Ch02.certificateV2_poissonRandomMeasureSupportCountable ∧
    Kyprianou.Ch02.certificateV2_poissonRandomMeasureIntegralLaws ∧
    Kyprianou.Ch02.certificateV2_largeJumpProcessLevy ∧
    Kyprianou.Ch02.certificateV2_sumOfIndependentLevyProcesses ∧
    Kyprianou.Ch02.certificateV2_compensatedBandIsL2Martingale ∧
    Kyprianou.Ch02.certificateV2_smallJumpLimitCadlag ∧
    Kyprianou.Ch02.certificateV2_levyItoDecomposition ∧
    Kyprianou.Ch02.certificateV2_boundedVariationCriterionCh02 ∧
    Kyprianou.Ch02.certificateV3_compoundPoissonDriftPathCriterionCh02V3 ∧
    Kyprianou.Ch02.certificateV3_independentSubordinationCh02V3 ∧
    Kyprianou.Ch02.certificateV3_subordinatorCriterionCh02V3 ∧
    Kyprianou.Ch02.certificateV4_markedCompoundPoissonRandomMeasureCh02V5 ∧
    Kyprianou.Ch02.certificateV3_poissonRandomMeasureExistsGenericCh02V3 ∧
    Kyprianou.Ch02.certificateV3_poissonRestrictionAndIndependenceCh02V3 ∧
    Kyprianou.Ch02.certificateV3_finiteRegionPoissonIntegralCh02V3 ∧
    Kyprianou.Ch02.certificateV3_compensatedGeneralRegionMartingaleCh02V3 ∧
    Kyprianou.Ch02.certificateV3_exercise2_1_AllPartsCh02V3 ∧
    Kyprianou.Ch02.certificateV3_exercise2_3_AllPartsCh02V3 ∧
    Kyprianou.Ch02.certificateV3_exercise2_4_AllPartsCh02V3 ∧
    Kyprianou.Ch02.certificateV3_exercise2_6_AllPartsCh02V3 ∧
    Kyprianou.Ch02.certificateV3_exercise2_8_AllPartsCh02V3 ∧
    Kyprianou.Ch02.certificateV3_exercise2_11_AllPartsCh02V3 ∧
    Kyprianou.Ch02.certificateV4_exercise2_2_AllPartsCh02V4 ∧
    Kyprianou.Ch02.certificateV3_exercise2_7_AllPartsCh02V3 ∧
    Kyprianou.Ch02.certificateV3_exercise2_10_AllPartsCh02V3 ∧
    Kyprianou.Ch02.certificateV3_exercise2_5_AllPartsCh02V3 ∧
    Kyprianou.Ch02.certificateV4_exercise2_9_AllPartsCh02V4 ∧
    Kyprianou.Ch02.certificateV4_exercise2_12_AllPartsCh02V4 ∧
    Kyprianou.Ch02.certificateV5_poissonRandomMeasureSupportGenericMeasurableSingletons := by
  exact ⟨
    Kyprianou.poissonRandomMeasureExists,
    Kyprianou.poissonRandomMeasureSupportCountable,
    Kyprianou.poissonRandomMeasureIntegralLaws,
    Kyprianou.largeJumpProcessLevy,
    Kyprianou.sumOfIndependentLevyProcesses,
    Kyprianou.compensatedBandIsL2MartingaleCorrected,
    Kyprianou.smallJumpLimitCadlagCorrected,
    Kyprianou.levyItoDecompositionCorrected,
    Kyprianou.boundedVariationCriterionCh02,
    Kyprianou.compoundPoissonDriftPathCriterionCh02V3,
    Kyprianou.independentSubordinationCh02V3,
    Kyprianou.subordinatorCriterionCh02V3,
    Kyprianou.markedCompoundPoissonRandomMeasureCh02V5,
    Kyprianou.poissonRandomMeasureExistsGenericCh02V3,
    Kyprianou.poissonRestrictionAndIndependenceCh02V3,
    Kyprianou.finiteRegionPoissonIntegralCh02V3,
    Kyprianou.compensatedGeneralRegionMartingaleCh02V3,
    Kyprianou.exercise2_1_AllPartsCh02V3,
    Kyprianou.exercise2_3_AllPartsCh02V3,
    Kyprianou.exercise2_4_AllPartsCh02V3,
    Kyprianou.exercise2_6_AllPartsCh02V3,
    Kyprianou.exercise2_8_AllPartsCh02V3,
    Kyprianou.exercise2_11_AllPartsCh02V3,
    Kyprianou.exercise2_2_AllPartsCh02V4,
    Kyprianou.exercise2_7_AllPartsCh02V3,
    Kyprianou.exercise2_10_AllPartsCh02V3,
    Kyprianou.exercise2_5_AllPartsCh02V3,
    Kyprianou.exercise2_9_AllPartsCh02V4,
    Kyprianou.exercise2_12_AllPartsCh02V4,
    Kyprianou.poissonRandomMeasureSupportGenericMeasurableSingletons
  ⟩

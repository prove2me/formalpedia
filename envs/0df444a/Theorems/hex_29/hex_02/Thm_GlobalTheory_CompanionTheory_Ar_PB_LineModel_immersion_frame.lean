-- Prove2me | Theorems.hex_29.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_immersion_frame
-- name    : GlobalTheory.CompanionTheory.Ar.PB.LineModel.immersion_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:07:37.079815+00:00
-- url     : https://prove2.me/theorems/29023906-9d93-5a43-8725-16d50e92c6c4
-- title:
--   Line Model: immersion frame
-- statement:
--   The Line Model construction uses the immersion frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/AffineChartParamCoverProjectiveLine.lean#L132-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/AffineChartParamCoverProjectiveLine.lean#L132-L145

import Mathlib
import Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
import Definitions.hex_7d.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLinePartitionContinuousCoe
import Definitions.hex_07.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsOpenKappaOpenNeighbourhood
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_68.hex_33.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.LineModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P MeasureTheory Matrix
open scoped ComplexOrder

theorem GlobalTheory.CompanionTheory.Ar.PB.LineModel.immersion_frame : IsFlagImmersionAt p1 frame ((0 : ℂ) : OnePoint ℂ) := by sorry

-- Prove2me | Theorems.hex_15.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_Small_LineModel_isGenH_line
-- name    : GlobalTheory.CompanionTheory.Ar.Small.LineModel.isGenH_line
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:49:07.857993+00:00
-- url     : https://prove2.me/theorems/15527caa-dd25-5321-b9ca-148fbd9638ae
-- title:
--   Line Model: is Gen H line
-- statement:
--   The Line Model construction uses the is Gen H line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/HasMultiplierLine.lean#L116-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/HasMultiplierLine.lean#L116-L127

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_a2.hex_02.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplierLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.LineModel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel
open ProjLine

theorem GlobalTheory.CompanionTheory.Ar.Small.LineModel.isGenH_line : IsGenH (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) fsLine1 1 := by sorry

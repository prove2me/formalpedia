-- Prove2me | Theorems.hex_2e.hex_8b.Thm_PositivityTheory_Xgp_fib_stereo_logSin_part
-- name    : PositivityTheory.Xgp.fib_stereo.logSin_part
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:56:26.164844+00:00
-- url     : https://prove2.me/theorems/2e8bba90-2749-40d5-84c9-5d825864f788
-- title:
--   fib stereo: log Sin part
-- statement:
--   The fib stereo construction uses the log Sin part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XFibStereo.lean#L54-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XFibStereo.lean#L54-L83

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_ba.hex_e0.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LintegralStereo
import Definitions.hex_5e.hex_f5.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XFibStereo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fib_stereo
open MeasureTheory Set
open scoped ENNReal NNReal

theorem PositivityTheory.Xgp.fib_stereo.logSin_part (a₀ a₁ : ℂ) :
    logSin 1 a₀ a₁ = (1 / 2) * Real.log ((1 - ∑ i, nF a₀ i * nF a₁ i) / 2) := by sorry

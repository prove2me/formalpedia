-- Prove2me | Theorems.hex_2b.hex_10.Thm_MultiProjectiveCoordinates_Val_mh_one
-- name    : MultiProjectiveCoordinates.Val.mh_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:46:55.937134+00:00
-- url     : https://prove2.me/theorems/2b101f96-a21b-59d1-800b-cfba9ec5376d
-- title:
--   Val: mh one
-- statement:
--   The Val construction uses the mh one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/AevalCoordProd.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/AevalCoordProd.lean#L47-L49

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_24.hex_91.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_AevalCoordProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MultiProjectiveCoordinates MultiProjectiveCoordinates.Val
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem MultiProjectiveCoordinates.Val.mh_one : IsMultiHomog (1 : MRing ι) 0 := by sorry

-- Prove2me | Theorems.hex_32.hex_4f.Thm_MultiProjectiveCoordinates_Val_mh_neg
-- name    : MultiProjectiveCoordinates.Val.mh_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:48:09.930681+00:00
-- url     : https://prove2.me/theorems/324f3b40-42a5-5803-a630-528ef8e06bd6
-- title:
--   Val: mh neg
-- statement:
--   The Val construction uses the mh neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/AevalCoordProd.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/AevalCoordProd.lean#L27-L30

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

theorem MultiProjectiveCoordinates.Val.mh_neg {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) : IsMultiHomog (-f) a := by sorry

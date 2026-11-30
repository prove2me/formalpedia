-- Prove2me | Theorems.hex_29.hex_dc.Thm_PositivityTheory_jumpWindows_UnitChartOperator_mulI_assoc
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.mulI_assoc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:27:15.041125+00:00
-- url     : https://prove2.me/theorems/29dc9dcf-5af1-58df-8db6-9c3c7353228f
-- title:
--   Unit Chart Operator: mul I assoc
-- statement:
--   The Unit Chart Operator construction uses the mul I assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L28-L29

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.UnitChartOperator
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι : Type} [Fintype ι] {a : ℕ}

theorem PositivityTheory.jumpWindows.UnitChartOperator.mulI_assoc (M N P : LieI ι a) : mulI (mulI M N) P = mulI M (mulI N P) := by sorry

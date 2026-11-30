-- Prove2me | Theorems.hex_11.hex_b6.Thm_PositivityTheory_jumpWindows_UnitChartOperator_exists_inv_bound
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.exists_inv_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:27:26.833643+00:00
-- url     : https://prove2.me/theorems/11b6fcf5-3d3a-58bb-9166-2a2b2d566880
-- title:
--   Unit Chart Operator: exists inv bound
-- statement:
--   The Unit Chart Operator construction uses the exists inv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L148-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L148-L174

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
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing

theorem PositivityTheory.jumpWindows.UnitChartOperator.exists_inv_bound : ∃ ε > (0 : ℝ), ∃ B : ℝ, ∀ M ∈ Metric.ball (oneI ι a) ε,
    ∃ g : GL (Fin a) (ι → ℂ), gI g = M ∧ ‖gI g⁻¹‖ ≤ B := by sorry

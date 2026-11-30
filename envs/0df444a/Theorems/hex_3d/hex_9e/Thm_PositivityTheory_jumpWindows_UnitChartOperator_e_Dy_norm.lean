-- Prove2me | Theorems.hex_3d.hex_9e.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_Dy_norm
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.e_Dy_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:27:32.198265+00:00
-- url     : https://prove2.me/theorems/3d9e51b5-40bc-5b5e-a0d0-18fbc68cd78c
-- title:
--   Unit Chart Operator: e Dy norm
-- statement:
--   The Unit Chart Operator construction uses the e Dy norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L486-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L486-L490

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
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {V : Type}

theorem PositivityTheory.jumpWindows.UnitChartOperator.e_Dy_norm (D : LieI ι a → V → X) (y : V) :
    ‖e_Dy D y‖ ≤ ∑ i, ‖e_crd (ι := ι) (a := a) i‖ * ‖D (e_b ι a i) y‖ := by sorry

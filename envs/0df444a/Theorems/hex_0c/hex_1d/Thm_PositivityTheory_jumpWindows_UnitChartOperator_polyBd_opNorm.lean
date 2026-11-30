-- Prove2me | Theorems.hex_0c.hex_1d.Thm_PositivityTheory_jumpWindows_UnitChartOperator_polyBd_opNorm
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.polyBd_opNorm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:31:06.69433+00:00
-- url     : https://prove2.me/theorems/0c1da4d0-965c-51ce-a5d6-281dd16e51dd
-- title:
--   Unit Chart Operator: poly Bd op Norm
-- statement:
--   The Unit Chart Operator construction uses the poly Bd op Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L235-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L235-L239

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
  (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X))

theorem PositivityTheory.jumpWindows.UnitChartOperator.polyBd_opNorm (hρ : PolyBd ρ) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ g : GL (Fin a) (ι → ℂ), ‖ρ g‖ ≤ C * (1 + ‖gI g‖ + ‖gI g⁻¹‖) ^ N := by sorry

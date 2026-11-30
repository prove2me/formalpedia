-- Prove2me | Theorems.hex_29.hex_29.Thm_PositivityTheory_jumpWindows_UnitChartOperator_rap_rho
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.rap_rho
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:31:04.856223+00:00
-- url     : https://prove2.me/theorems/2929d911-ecdc-55e5-b9a7-e3a82f74dc34
-- title:
--   Unit Chart Operator: rap rho
-- statement:
--   The Unit Chart Operator construction uses the rap rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L284-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L284-L328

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
open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)}

theorem PositivityTheory.jumpWindows.UnitChartOperator.rap_rho (hρ : PolyBd ρ) {u : V → GL (Fin a) (ι → ℂ)} {L : V →L[ℝ] LieI ι a}
    (hu : ∀ y, (u y).val = 1 + Matrix.of (L y)) (hu' : ∀ y, (u y)⁻¹.val = 1 - Matrix.of (L y))
    {H : V → X} (hH : Rap H) (hd : ∀ y, ∃ D : LieI ι a →L[ℝ] X, HasFDerivAt (orb ρ (H y)) D (oneI ι a)) :
    Rap (fun y => ρ (u y) (H y)) := by sorry

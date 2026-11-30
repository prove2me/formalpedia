-- Prove2me | Theorems.hex_3c.hex_92.Thm_PositivityTheory_jumpWindows_UnitChartOperator_hasFDerivAt_orb_at
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.hasFDerivAt_orb_at
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:30:26.805197+00:00
-- url     : https://prove2.me/theorems/3c927bb0-7efc-5571-9077-f9679bd0047c
-- title:
--   Unit Chart Operator: has FDeriv At orb at
-- statement:
--   The Unit Chart Operator construction uses the has FDeriv At orb at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L221-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L221-L233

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

theorem PositivityTheory.jumpWindows.UnitChartOperator.hasFDerivAt_orb_at {v : X} {D : LieI ι a →L[ℝ] X} (hD : HasFDerivAt (orb ρ v) D (oneI ι a))
    (g : GL (Fin a) (ι → ℂ)) :
    HasFDerivAt (orb ρ v) (((ρ g).restrictScalars ℝ).comp (D.comp (lmul (gI g⁻¹)))) (gI g) := by sorry

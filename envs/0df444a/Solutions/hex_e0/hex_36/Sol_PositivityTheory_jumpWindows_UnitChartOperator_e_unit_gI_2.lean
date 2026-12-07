-- Prove2me | solution 2 for PositivityTheory.jumpWindows.UnitChartOperator.e_unit_gI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:17:48.419885+00:00
-- url     : https://prove2.me/submissions/573d3dbd-e6ca-4023-95f6-16963afe0514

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
theorem solution (g : GL (Fin a) (ι → ℂ)) (h : IsUnit (Matrix.of (gI g))) : h.unit = g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

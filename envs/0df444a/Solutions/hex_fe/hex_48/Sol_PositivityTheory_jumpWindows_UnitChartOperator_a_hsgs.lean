-- Prove2me | solution 1 for PositivityTheory.jumpWindows.UnitChartOperator.a_hsgs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:41:38.18891+00:00
-- url     : https://prove2.me/submissions/4bc7fa2c-9f33-4df5-a667-4def42565f83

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
namespace PositivityTheory.jumpWindows.UnitChartOperator
theorem _root_.solution : HasSummableGeomSeries (Matrix (Fin a) (Fin a) (ι → ℂ)) := by
  letI : NormedSpace ℝ (Matrix (Fin a) (Fin a) (ι → ℂ)) := Matrix.linftyOpNormedSpace
  have : FiniteDimensional ℝ (Matrix (Fin a) (Fin a) (ι → ℂ)) := by infer_instance
  have := FiniteDimensional.complete ℝ (Matrix (Fin a) (Fin a) (ι → ℂ))
  infer_instance
end PositivityTheory.jumpWindows.UnitChartOperator

-- Prove2me | solution 2 for PositivityTheory.jumpWindows.ConjugationOnUnits.continuous_ch
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:50:44.79893+00:00
-- url     : https://prove2.me/submissions/6c121595-fb20-480f-be7c-8bad5c92f7e6

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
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
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits
variable {V P X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [μ.IsAddHaarMeasure] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℂ X] (β : V →L[ℝ] V →L[ℝ] ℝ)
theorem solution (y : V) : Continuous fun x : V => Complex.exp (-(β x y : ℝ) * Complex.I) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)

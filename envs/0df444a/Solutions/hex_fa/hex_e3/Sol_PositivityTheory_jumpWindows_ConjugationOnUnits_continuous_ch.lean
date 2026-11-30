-- Prove2me | solution 1 for PositivityTheory.jumpWindows.ConjugationOnUnits.continuous_ch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:32:29.246136+00:00
-- url     : https://prove2.me/submissions/693042c3-3f4e-4d17-b1d3-69c20554f5da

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
namespace PositivityTheory.jumpWindows.ConjugationOnUnits
theorem _root_.solution (y : V) : Continuous fun x : V => Complex.exp (-(β x y : ℝ) * Complex.I) := by
  have : Continuous fun x : V => β x y := β.continuous₂.comp (continuous_id.prodMk continuous_const)
  fun_prop
end PositivityTheory.jumpWindows.ConjugationOnUnits

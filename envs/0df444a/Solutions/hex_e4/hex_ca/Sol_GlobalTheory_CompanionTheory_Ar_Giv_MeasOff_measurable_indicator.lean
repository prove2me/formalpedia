-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.MeasOff.measurable_indicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:12:14.129466+00:00
-- url     : https://prove2.me/submissions/46fd545e-0b06-4799-b6fa-b48f62efd0b8

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
namespace GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
theorem _root_.solution {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} (hU : IsOpen U) {g : X → ℝ} (hg : ContinuousOn g U) :
    Measurable (U.indicator g) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact hg.measurable_piecewise continuousOn_const hU.measurableSet
end GlobalTheory.CompanionTheory.Ar.Giv.MeasOff

-- Prove2me | Theorems.hex_01.hex_42.Thm_MeasureTheory_Measure_addHaar_closedEBall_div
-- name    : MeasureTheory.Measure.addHaar_closedEBall_div
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:45:10.929782+00:00
-- url     : https://prove2.me/theorems/01422526-98ee-4f59-b134-2b36500eadd6
-- title:
--   Measure Theory Measure: add Haar closed EBall div
-- statement:
--   The source theorem `MeasureTheory.Measure.addHaar_closedEBall_div` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/MeasureTheory.lean#L245-L253

import Definitions.hex_20.hex_9c.Def_BrownianMotion_Auxiliary_ENNReal_F000_BM8fd8dc52
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Topology.MetricSpace.MetricSeparated


/-!
# Measure theory lemmas to be upstreamed to Mathlib
-/


open MeasureTheory WithLp

open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

section CondExp

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} {f g : Ω → E}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

end CondExp

attribute [fun_prop] aemeasurable_id'

namespace ProbabilityTheory

section covariance

end covariance

end ProbabilityTheory

--generalizing `MeasureTheory.Measure.addHaar_ball_center`

open Metric

theorem MeasureTheory.Measure.addHaar_closedEBall_div {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (x y : E) (r s : ℝ≥0∞) :
    μ (closedEBall x r) / μ (closedEBall y s) = (r / s) ^ Module.finrank ℝ E := by sorry

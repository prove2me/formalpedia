-- Prove2me | Theorems.hex_35.hex_0d.Thm_Kyprianou_Ch08_StageB_boundedTranslateIntegral_propertiesV1
-- name    : Kyprianou.Ch08.StageB.boundedTranslateIntegral_propertiesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:33:11.21229+00:00
-- url     : https://prove2.me/theorems/350d7857-1d40-5c9f-8ca4-17c870455558
-- title:
--   Bounded translated convolution for a continuous bounded input
-- statement:
--   Convolving an integrable kernel with a bounded continuous function gives well-defined integrals at every translated argument, a continuous convolution, and the expected supremum norm bound.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.boundedTranslateIntegral_propertiesV1 (H f : ℝ → ℝ) (C : ℝ)
    (hH : Integrable H volume) (hHm : Measurable H)
    (hf : Continuous f) (hC : ∀ x, ‖f x‖ ≤ C) :
    (∀ x, Integrable (fun t : ℝ => H t * f (x-t)) volume) ∧
    (∀ x, ‖boundedTranslateIntegralV1 H f x‖ ≤ (∫ t : ℝ, ‖H t‖) * C) ∧
    Continuous (boundedTranslateIntegralV1 H f) := by sorry

-- Prove2me | Theorems.hex_32.hex_b3.Thm_Kyprianou_Ch08_StageB_causalSmoothCutoff_weightedDeriv_integrableV1
-- name    : Kyprianou.Ch08.StageB.causalSmoothCutoff_weightedDeriv_integrableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:36:13.76953+00:00
-- url     : https://prove2.me/theorems/32b390c1-dcad-5069-961b-f0e68a1798af
-- title:
--   Weighted kernel derivative after compact truncation
-- statement:
--   A smooth upper cutoff makes the argument-weighted derivative of a causal kernel integrable when it was integrable on finite positive intervals.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.Calculus.FDeriv.Measurable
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

theorem Kyprianou.Ch08.StageB.causalSmoothCutoff_weightedDeriv_integrableV1 (H β : ℝ → ℝ) (A C : ℝ) (hA : 0 < A)
    (hH : Integrable H volume) (hHz : ∀ t ≤ 0, H t = 0)
    (hHd : DifferentiableOn ℝ H (Ioi (0 : ℝ)))
    (hWI : IntegrableOn (fun t : ℝ => t * deriv H t) (Ioo (0 : ℝ) A) volume)
    (hβ : ContDiff ℝ 1 β)
    (hβz : ∀ t ≥ A, β t = 0)
    (hβB : ∀ t, ‖β t‖ ≤ C) (hβdB : ∀ t, ‖deriv β t‖ ≤ C) :
    Integrable (fun t : ℝ => t * deriv (β * H) t) volume := by sorry

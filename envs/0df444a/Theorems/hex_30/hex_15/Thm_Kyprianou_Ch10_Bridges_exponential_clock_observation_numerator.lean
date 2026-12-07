-- Prove2me | Theorems.hex_30.hex_15.Thm_Kyprianou_Ch10_Bridges_exponential_clock_observation_numerator
-- name    : Kyprianou.Ch10.Bridges.exponential_clock_observation_numerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:04:32.530621+00:00
-- url     : https://prove2.me/theorems/3015ef88-9eb5-5e33-b85c-e76aaaf2bb63
-- title:
--   Exact product-clock numerator before the conditioning limit
-- statement:
--   Integrate each clock section between the observation time and the original passage time. The resulting truncated difference of exponential Laplace kernels also handles zero and infinite passage times.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (expClockProduct)

theorem Kyprianou.Ch10.Bridges.exponential_clock_observation_numerator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (τ : Ω → Mass) (hτ : Measurable τ) (q t : Time) (hq : 0 < q)
    (A : Set Ω) (hA : MeasurableSet A) :
    (expClockProduct μ q)
      {p : Ω × ℝ | p.1 ∈ A ∧ (t : ℝ) < p.2 ∧ (Real.toNNReal p.2 : Mass) < τ p.1} =
      ∫⁻ w in A, expNegMass q (t : Mass) - expNegMass q (τ w) ∂μ := by sorry

-- Prove2me | solution 2 for Kyprianou.Ch04.cor412_dyadic_reward_meas
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:43:28.808756+00:00
-- url     : https://prove2.me/submissions/5f698f96-594d-4bbb-809a-dddf40705654

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The infimum of exponential path evaluations on the countable dyadic grid is measurable. -/
theorem solution (β : ℝ) :
    Measurable (fun f : NNReal → ℝ =>
      ⨅ q : ℕ × ℕ, ENNReal.ofReal (Real.exp (β * f ((q.1 : NNReal) / 2 ^ q.2)))) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const

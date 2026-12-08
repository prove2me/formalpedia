-- Prove2me | solution 3 for Kyprianou.Ch04.cor412_dyadic_reward_meas
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:30.541503+00:00
-- url     : https://prove2.me/submissions/7dd856d5-d970-48c3-bcd4-422c2a193091

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The infimum of exponential path evaluations on the countable dyadic grid is measurable. -/
theorem solution (β : ℝ) :
    Measurable (fun f : NNReal → ℝ =>
      ⨅ q : ℕ × ℕ, ENNReal.ofReal (Real.exp (β * f ((q.1 : NNReal) / 2 ^ q.2)))) := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop

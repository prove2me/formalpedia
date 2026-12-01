-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.geomPartialSumLeOneV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:50:02.303339+00:00
-- url     : https://prove2.me/submissions/32401475-d080-408c-b71d-f5c7b7e9f348

import Mathlib
set_option autoImplicit false
theorem solution
    (q : Real) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : Nat) :
    (1 - q) * ∑ i ∈ Finset.range n, q ^ i ≤ 1 := by
  have h : (1 - q) * ∑ i ∈ Finset.range n, q ^ i = 1 - q ^ n := by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [h]
  have hpow : 0 ≤ q ^ n := pow_nonneg hq0 n
  linarith

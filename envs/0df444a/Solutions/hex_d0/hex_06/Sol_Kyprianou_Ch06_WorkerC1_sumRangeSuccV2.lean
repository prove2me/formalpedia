-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.sumRangeSuccV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:37:23.109261+00:00
-- url     : https://prove2.me/submissions/aa5e38d7-c2af-4fa9-aafd-a949ce6020dc

import Mathlib
set_option autoImplicit false
theorem solution
    (n : Nat) (f : Nat → Real) : ∑ i ∈ Finset.range (n + 1), f i = (∑ i ∈ Finset.range n, f i) + f n := by
  exact Finset.sum_range_succ f n

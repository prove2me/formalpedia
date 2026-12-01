-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.sumRangeZeroSuccV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:55:05.101636+00:00
-- url     : https://prove2.me/submissions/d681f96a-bb21-47e8-a741-1b238e117427

import Mathlib
set_option autoImplicit false
theorem solution
    (f : Nat → Real) : ∑ i ∈ Finset.range (0 + 1), f i = f 0 := by
  simp

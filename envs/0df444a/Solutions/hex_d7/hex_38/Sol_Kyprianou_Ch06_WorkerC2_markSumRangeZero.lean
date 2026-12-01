-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.markSumRangeZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:26:02.449219+00:00
-- url     : https://prove2.me/submissions/4aeed494-af4d-43a4-a080-5668b885af6b

import Mathlib
set_option autoImplicit false
theorem solution (M : Nat → Real) :
    ∑ i ∈ Finset.range 0, M i = 0 := by
  simp

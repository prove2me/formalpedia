-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.discountProdRangeOne
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:49:37.721465+00:00
-- url     : https://prove2.me/submissions/f83bdf83-5d9b-4337-9cdf-4d3cbde793f3

import Mathlib
set_option autoImplicit false
theorem solution (f : Nat → Real) : ∏ i ∈ Finset.range 1, f i = f 0 := by
  simp

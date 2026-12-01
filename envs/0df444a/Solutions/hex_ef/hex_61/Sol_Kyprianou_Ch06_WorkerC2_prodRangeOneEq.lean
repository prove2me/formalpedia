-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.prodRangeOneEq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:07:56.606297+00:00
-- url     : https://prove2.me/submissions/943bb305-cee1-4395-a4c8-e7cf91da5f6a

import Mathlib
set_option autoImplicit false
theorem solution (f : Nat → Real) : ∏ i ∈ Finset.range 1, f i = f 0 := by
  simp

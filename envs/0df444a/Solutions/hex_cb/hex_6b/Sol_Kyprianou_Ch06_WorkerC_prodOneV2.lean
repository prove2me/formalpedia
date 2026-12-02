-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.prodOneV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:08:46.100377+00:00
-- url     : https://prove2.me/submissions/4abd3ea8-8c2f-433f-90f8-5340de2f08f8

import Mathlib
set_option autoImplicit false
theorem solution
    (f : Nat → Real) : ∏ i ∈ Finset.range 1, f i = f 0 := by
  simp

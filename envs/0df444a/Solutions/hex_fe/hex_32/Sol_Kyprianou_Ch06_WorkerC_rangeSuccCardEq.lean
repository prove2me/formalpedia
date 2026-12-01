-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.rangeSuccCardEq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:36:39.550163+00:00
-- url     : https://prove2.me/submissions/ede513de-1913-4060-b3b5-1617dacd9f60

import Mathlib
set_option autoImplicit false
theorem solution
    (n : Nat) : (Finset.range (n + 1)).card = n + 1 := by
  simp

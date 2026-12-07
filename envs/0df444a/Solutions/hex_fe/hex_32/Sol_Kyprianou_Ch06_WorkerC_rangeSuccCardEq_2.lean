-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.rangeSuccCardEq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:18.757488+00:00
-- url     : https://prove2.me/submissions/49360559-ecb5-413e-8f51-a4c70c059511

import Mathlib
set_option autoImplicit false
theorem solution
    (n : Nat) : (Finset.range (n + 1)).card = n + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

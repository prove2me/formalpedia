-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.natCastNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.317201+00:00
-- url     : https://prove2.me/submissions/60bcca7f-ead4-4f73-bbe0-98c06b2bb2f4

import Mathlib
set_option autoImplicit false
theorem solution
    (n : Nat) : 0 ≤ (n : Real) := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind

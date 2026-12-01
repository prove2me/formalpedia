-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.natCastNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:02:10.109348+00:00
-- url     : https://prove2.me/submissions/cc4da209-fb57-44ec-95e2-df48ed6582ca

import Mathlib
set_option autoImplicit false
theorem solution
    (n : Nat) : 0 ≤ (n : Real) := by
  exact Nat.cast_nonneg n

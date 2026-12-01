-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.mulLeMulOfNonneg
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:39:15.705699+00:00
-- url     : https://prove2.me/submissions/a2ec6241-302c-41b6-b079-9f50dde2463a

import Mathlib
set_option autoImplicit false
theorem solution (a b c d : Real) (hab : a ≤ b) (hcd : c ≤ d)
    (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d :=
  mul_le_mul hab hcd hc hb

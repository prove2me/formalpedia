-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.sqLeSelfOfUnitInterval
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:59:25.521776+00:00
-- url     : https://prove2.me/submissions/14f942ac-b62f-4382-bd5d-fc8d810ffba8

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) (h0 : 0 ≤ a) (h1 : a ≤ 1) : a * a ≤ a := by
  simpa using mul_le_mul_of_nonneg_right h1 h0

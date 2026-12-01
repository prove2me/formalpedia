-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.sqSubLeTwoMulAddSq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:01:27.276041+00:00
-- url     : https://prove2.me/submissions/db4770ad-e08a-40be-b2bc-9e3afb7d7f43

import Mathlib
set_option autoImplicit false
theorem solution (a b : Real) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a + b)]

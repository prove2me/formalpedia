-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.discountFactorNonneg
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:23:57.175733+00:00
-- url     : https://prove2.me/submissions/ce492890-1e2a-49f1-b610-a683af5be876

import Mathlib
set_option autoImplicit false
theorem solution (t : Real) : 0 ≤ Real.exp (-t) :=
  le_of_lt (Real.exp_pos _)

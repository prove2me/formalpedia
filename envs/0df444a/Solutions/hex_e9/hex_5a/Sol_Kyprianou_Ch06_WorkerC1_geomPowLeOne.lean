-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.geomPowLeOne
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:26:34.283006+00:00
-- url     : https://prove2.me/submissions/08b223d4-a0be-4f1e-9971-d41b82077727

import Mathlib
set_option autoImplicit false
theorem solution (q : Real) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : Nat) :
    q ^ n ≤ 1 :=
  pow_le_one₀ hq0 hq1

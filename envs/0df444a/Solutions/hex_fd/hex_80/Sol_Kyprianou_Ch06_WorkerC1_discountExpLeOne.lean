-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.discountExpLeOne
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:33:23.22675+00:00
-- url     : https://prove2.me/submissions/6c740e72-f959-4b64-9349-367f084445bf

import Mathlib
set_option autoImplicit false
theorem solution
    (d : Real) (hd : 0 ≤ d) : Real.exp (-d) ≤ 1 := by
  have hneg : -d ≤ 0 := by linarith
  exact (Real.exp_le_one_iff.mpr hneg)

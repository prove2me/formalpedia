-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.prodFinOneEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:54:53.570466+00:00
-- url     : https://prove2.me/submissions/c798369b-5e90-47da-9075-5d046d50db3b

import Mathlib
set_option autoImplicit false
theorem solution
    (f : Fin 1 → Real) : ∏ i : Fin 1, f i = f ⟨0, Nat.zero_lt_one⟩ := by
  simp

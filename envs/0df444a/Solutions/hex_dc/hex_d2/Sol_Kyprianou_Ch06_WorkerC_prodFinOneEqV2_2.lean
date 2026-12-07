-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.prodFinOneEqV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:21.047826+00:00
-- url     : https://prove2.me/submissions/e9016809-9d2f-468b-85ee-8ff9bdaab05b

import Mathlib
set_option autoImplicit false
theorem solution
    (f : Fin 1 → Real) : ∏ i : Fin 1, f i = f ⟨0, Nat.zero_lt_one⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

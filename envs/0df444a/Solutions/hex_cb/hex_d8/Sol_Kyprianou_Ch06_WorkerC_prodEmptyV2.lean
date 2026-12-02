-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.prodEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:11:47.628862+00:00
-- url     : https://prove2.me/submissions/71f45463-60bc-4f68-8c4f-cb33522ce916

import Mathlib
set_option autoImplicit false
theorem solution
    (f : Nat -> Real) : ∏ i ∈ Finset.range 0, f i = 1 := by
  simp

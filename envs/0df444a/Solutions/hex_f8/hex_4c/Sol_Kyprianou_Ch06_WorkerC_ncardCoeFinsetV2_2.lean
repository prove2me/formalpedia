-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.ncardCoeFinsetV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:58.650487+00:00
-- url     : https://prove2.me/submissions/13dcb906-1b0f-4219-b66f-9ebb1316ce1d

import Mathlib.Data.Set.Card
set_option autoImplicit false
theorem solution
    (s : Finset Nat) :
    Set.ncard (↑s : Set Nat) = s.card := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

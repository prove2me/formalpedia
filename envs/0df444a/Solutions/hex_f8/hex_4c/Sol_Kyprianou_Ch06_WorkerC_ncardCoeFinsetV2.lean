-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.ncardCoeFinsetV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:41:34.373654+00:00
-- url     : https://prove2.me/submissions/2295c83c-922a-40f3-9f53-c7795d6322c2

import Mathlib
set_option autoImplicit false
theorem solution
    (s : Finset Nat) :
    Set.ncard (↑s : Set Nat) = s.card := by
  exact Set.ncard_coe_finset s

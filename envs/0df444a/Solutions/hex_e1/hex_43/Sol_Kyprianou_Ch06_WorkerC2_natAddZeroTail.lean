-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.natAddZeroTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:28:52.126578+00:00
-- url     : https://prove2.me/submissions/d9d08059-fbd6-42b9-9f5d-e14595e33dd7

import Mathlib
set_option autoImplicit false
theorem solution (n : Nat) : n + 0 = n :=
  Nat.add_zero n

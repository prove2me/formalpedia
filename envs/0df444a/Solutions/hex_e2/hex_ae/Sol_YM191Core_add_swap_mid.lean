-- Prove2me | solution 1 for YM191Core.add_swap_mid
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:31:03.476373+00:00
-- url     : https://prove2.me/submissions/8d36cf03-80b5-4f66-bd10-bd23de9bb0dd

import Mathlib

theorem solution (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  omega

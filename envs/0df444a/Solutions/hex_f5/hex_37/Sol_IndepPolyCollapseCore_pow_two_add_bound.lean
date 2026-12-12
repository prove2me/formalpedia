-- Prove2me | solution 1 for IndepPolyCollapseCore.pow_two_add_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:08:52.349128+00:00
-- url     : https://prove2.me/submissions/b7aba0f0-f16f-4972-a2b1-ec0d1e91de30

import Mathlib
theorem solution (m : Nat) (hm : 4 ≤ m) : m ≤ 2 ^ m := Nat.lt_two_pow_self.le

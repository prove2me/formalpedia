-- Prove2me | solution 1 for IndepPolyCollapseCore.two_pow_beats_quad_10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:10:09.282497+00:00
-- url     : https://prove2.me/submissions/3ec1a0fe-a48d-4973-82d1-150b5ece80dd

import Mathlib
theorem solution (m : Nat) (hm : 10 ≤ m) :
    2 * ((m + 1) * (3 * m + 4)) < 2 ^ m + m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith

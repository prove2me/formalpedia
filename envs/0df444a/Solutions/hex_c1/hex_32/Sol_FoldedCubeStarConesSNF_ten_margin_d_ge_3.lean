-- Prove2me | solution 1 for FoldedCubeStarConesSNF.ten_margin_d_ge_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:19:43.415521+00:00
-- url     : https://prove2.me/submissions/fbe06a17-06fc-46d0-87c5-eaa8f7d9953d

import Mathlib
theorem solution (d : Nat) (hd : 3 ≤ d) :
    2 * ((d + 1) * (d + 1)) + 2 ^ d ≤ 2 ^ (d + 1) * d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h2 : 2 ^ (n + 1 + 1) = 4 * 2 ^ n := by ring
    rw [h1] at ih
    rw [h2, h1]
    have := Nat.one_le_two_pow (n := n)
    nlinarith [ih, this, hn]

-- Prove2me | solution 1 for FoldedCubeStarConesSNF.strong_core_d_ge_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:16:13.525838+00:00
-- url     : https://prove2.me/submissions/73ceddc7-d16a-438a-b257-7abb36d0e56e

import Mathlib.Tactic

theorem solution (d : Nat) (hd : 3 ≤ d) :
    2 * ((d + 2) * (d + 2)) < 2 ^ d * (d + 5) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

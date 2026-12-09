-- Prove2me | solution 1 for GromovDistanceSNFCore.weighted_tree_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:06:24.542089+00:00
-- url     : https://prove2.me/submissions/aed6d340-55c9-4e9c-9b19-6de3e79d39e2

theorem solution (n : Nat) (hn : 3 <= n) :
    2 + (n - 3) + 1 = n := by
  omega

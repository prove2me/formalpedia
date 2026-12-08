-- Prove2me | solution 1 for SignedGraphDnSNFCore.neg_star_even_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:54:03.101881+00:00
-- url     : https://prove2.me/submissions/5fd39784-5d43-426c-aaa8-059edb42193d

theorem solution (n : Nat) (hn : 4 <= n) :
    1 + 1 + 1 + (n - 4) + 1 = n := by
  omega

-- Prove2me | solution 1 for SignedGraphDnSNFCore.antibalanced_clique_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:55:09.959098+00:00
-- url     : https://prove2.me/submissions/a81c0181-d4b0-4dc0-9abc-e48bf9437389

theorem solution (n : Nat) (hn : 3 <= n) :
    1 + (n - 2) + 1 = n := by
  omega

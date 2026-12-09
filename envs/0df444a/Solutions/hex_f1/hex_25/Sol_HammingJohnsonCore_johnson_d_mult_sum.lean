-- Prove2me | solution 1 for HammingJohnsonCore.johnson_d_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:31:35.088756+00:00
-- url     : https://prove2.me/submissions/71bec15b-7bc6-4684-a321-f97bf4ab64c2

theorem solution (N n : Nat) (hn : 2 ≤ n) (hN : n ≤ N) :
    (n - 2) + 1 + 1 + (N - n) = N := by
  omega

-- Prove2me | solution 1 for HammingJohnsonCore.johnson_dl_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:31:51.550967+00:00
-- url     : https://prove2.me/submissions/4df6e451-3ad6-4a39-98bc-63d3d9104e1f

theorem solution (N n : Nat) (hn : 2 ≤ n) (hN : 2 * n ≤ N) :
    (n - 2) + 1 + 1 + (N - 2 * n) + 1 + (n - 2) + 1 = N := by
  omega

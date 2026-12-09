-- Prove2me | solution 1 for SignedLaplacianSNFCore.bal_unit_prefix_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:18:29.317638+00:00
-- url     : https://prove2.me/submissions/7d5773be-8d19-481a-b466-2a59080c0556

theorem solution (n m r : Nat) (hmn : n - 1 <= m)
    (hm2 : m + 2 <= 2 * n) (hr : r <= m + 1 - n) : 2 * n - 2 - m <= (n - 1) - r := by omega

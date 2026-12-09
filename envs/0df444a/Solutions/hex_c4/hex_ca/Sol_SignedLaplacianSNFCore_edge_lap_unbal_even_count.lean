-- Prove2me | solution 1 for SignedLaplacianSNFCore.edge_lap_unbal_even_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:17:05.821053+00:00
-- url     : https://prove2.me/submissions/6b96fb94-c54c-424f-a765-cc7457581bf0

theorem solution (n m : Nat) (hn : 2 <= n) (hmn : n <= m) :
    (n - 2) + 2 + (m - n) = m := by omega

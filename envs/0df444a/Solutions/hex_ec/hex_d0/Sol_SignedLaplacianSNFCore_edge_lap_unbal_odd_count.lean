-- Prove2me | solution 1 for SignedLaplacianSNFCore.edge_lap_unbal_odd_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:16:49.289595+00:00
-- url     : https://prove2.me/submissions/74115d8a-596d-418f-8ebc-33487562f25c

theorem solution (n m : Nat) (hn : 1 <= n) (hmn : n <= m) :
    (n - 1) + 1 + (m - n) = m := by omega

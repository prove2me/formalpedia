-- Prove2me | solution 1 for SignedLaplacianSNFCore.subdiv_bal_sparse_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:19:47.04321+00:00
-- url     : https://prove2.me/submissions/73ffb00b-8b26-4138-8de2-4865b4bc57d4

theorem solution (n m k : Nat) (hn : 1 <= n)
    (hmn : n - 1 <= m) (hm2 : m + 2 <= 2 * n) :
    (k - 1) * m + (2 * n - 2 - m) + (m + 1 - n) + 1 = n + (k - 1) * m := by omega

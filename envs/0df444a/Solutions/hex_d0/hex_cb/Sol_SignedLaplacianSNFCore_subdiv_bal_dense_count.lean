-- Prove2me | solution 1 for SignedLaplacianSNFCore.subdiv_bal_dense_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:19:35.834893+00:00
-- url     : https://prove2.me/submissions/5e406e5a-0db8-4dfa-bcb5-04f726768bad

theorem solution (n m k : Nat) (hn : 1 <= n) (hk : 2 <= k) (h2n : 2 * n - 2 <= m) :
    ((k - 2) * m + 2 * n - 2) + (m + 2 - 2 * n) + (n - 1) + 1 = n + (k - 1) * m := by
  have h1 : k - 1 = (k - 2) + 1 := by omega
  rw [h1, Nat.add_mul, Nat.one_mul]
  omega

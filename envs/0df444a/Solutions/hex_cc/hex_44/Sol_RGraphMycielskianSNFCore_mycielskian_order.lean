-- Prove2me | solution 1 for RGraphMycielskianSNFCore.mycielskian_order
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:48:39.520885+00:00
-- url     : https://prove2.me/submissions/536d5dec-59db-4a98-b047-8a48d9caa059

theorem solution (n r : Nat) (hr : 1 <= r) :
    (r - 1) * n + (n + 1) = r * n + 1 := by
  have h1 : (r - 1) * n + n = r * n := by
    calc
      (r - 1) * n + n = (r - 1) * n + 1 * n := by rw [Nat.one_mul]
      _ = ((r - 1) + 1) * n := by rw [← Nat.add_mul]
      _ = r * n := by
          have : r - 1 + 1 = r := by omega
          rw [this]
  omega

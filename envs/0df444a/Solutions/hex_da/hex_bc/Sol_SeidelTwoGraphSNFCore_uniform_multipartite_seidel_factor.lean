-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.uniform_multipartite_seidel_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:54:52.114116+00:00
-- url     : https://prove2.me/submissions/0da80e81-a419-4abb-9627-84864bced686

theorem solution (k m : Nat) (hk : k ≥ 2) (hm : m ≥ 1) :
    k * m - (2 * m - 1) = (k - 2) * m + 1 := by
  cases k with
  | zero => omega
  | succ k1 =>
    cases k1 with
    | zero => omega
    | succ k2 =>
      have hsub : k2 + 1 + 1 - 2 = k2 := by omega
      rw [hsub, Nat.succ_mul, Nat.succ_mul]
      omega

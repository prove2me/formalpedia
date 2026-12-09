-- Prove2me | solution 2 for JoinMultipartiteSNFCore.uniform_multipartite_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:16:34.404244+00:00
-- url     : https://prove2.me/submissions/df87aad5-4052-4128-8c20-71bd7e63c291

theorem solution (k m : Nat) (hm : m ≥ 3) :
    k * m = k + k * (m - 2) + k := by
  cases m with
  | zero => omega
  | succ m1 =>
    cases m1 with
    | zero => omega
    | succ m2 =>
      have hsub : m2 + 1 + 1 - 2 = m2 := by omega
      rw [hsub, Nat.mul_succ, Nat.mul_succ]
      omega

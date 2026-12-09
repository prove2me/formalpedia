-- Prove2me | solution 2 for JoinMultipartiteSNFCore.lex_indep_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:18:20.927092+00:00
-- url     : https://prove2.me/submissions/889ab346-fc1f-4ff8-9093-88ddaa388350

theorem solution (n m : Nat) (hm : m ≥ 2) :
    n * (m - 2) + 2 * n = n * m := by
  cases m with
  | zero => omega
  | succ m1 =>
    cases m1 with
    | zero => omega
    | succ k =>
      have hsub : k + 1 + 1 - 2 = k := by omega
      rw [hsub, Nat.mul_succ, Nat.mul_succ]
      omega

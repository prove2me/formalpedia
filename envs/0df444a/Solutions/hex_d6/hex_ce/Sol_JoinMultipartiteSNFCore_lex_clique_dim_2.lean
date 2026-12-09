-- Prove2me | solution 2 for JoinMultipartiteSNFCore.lex_clique_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:18:04.357365+00:00
-- url     : https://prove2.me/submissions/f7cc5536-fd92-43b9-a542-ac2f1e0648dc

theorem solution (n m : Nat) (hm : m ≥ 1) :
    n * (m - 1) + n = n * m := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_succ]

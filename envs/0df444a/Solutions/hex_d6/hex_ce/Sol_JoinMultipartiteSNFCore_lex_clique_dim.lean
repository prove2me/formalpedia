-- Prove2me | solution 1 for JoinMultipartiteSNFCore.lex_clique_dim
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:15:18.619543+00:00
-- url     : https://prove2.me/submissions/7ea695b4-8bf3-485e-9c75-9c6bd9d965e3


theorem solution (n m : Nat) (hm : m ≥ 1) :
    n * (m - 1) + n = n * m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [show j + 1 - 1 = j by omega]
  grind
#print axioms solution

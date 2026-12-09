-- Prove2me | solution 1 for JoinMultipartiteSNFCore.lex_indep_dim
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:15:16.064931+00:00
-- url     : https://prove2.me/submissions/6dd6a496-b28d-48da-9fdc-fe70a70e1280


theorem solution (n m : Nat) (hm : m ≥ 2) :
    n * (m - 2) + 2 * n = n * m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  rw [show j + 2 - 2 = j by omega]
  grind
#print axioms solution

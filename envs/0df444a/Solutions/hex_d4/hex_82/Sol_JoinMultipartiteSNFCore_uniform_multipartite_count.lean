-- Prove2me | solution 1 for JoinMultipartiteSNFCore.uniform_multipartite_count
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:13:36.455994+00:00
-- url     : https://prove2.me/submissions/8aa6ddda-4b80-4f32-96cc-03b434555a8f


theorem solution (k m : Nat) (hm : m ≥ 3) :
    k * m = k + k * (m - 2) + k := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
  rw [show j + 3 - 2 = j + 1 by omega]
  grind
#print axioms solution

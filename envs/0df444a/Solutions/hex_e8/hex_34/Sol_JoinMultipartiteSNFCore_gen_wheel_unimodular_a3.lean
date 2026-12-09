-- Prove2me | solution 1 for JoinMultipartiteSNFCore.gen_wheel_unimodular_a3
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:15:08.602696+00:00
-- url     : https://prove2.me/submissions/1cb56d94-1d31-4b6c-a910-ddc5fe229132


theorem solution :
    (3 - 2) * 9 - 4 * (3 - 1) = 1 ∧ 4 * (3 - 1) - (3 - 2) * 7 = 1 := by
  intros
  first | omega | decide | simp | (simp; omega) | grind
#print axioms solution

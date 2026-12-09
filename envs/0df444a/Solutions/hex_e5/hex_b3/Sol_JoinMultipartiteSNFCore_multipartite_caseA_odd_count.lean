-- Prove2me | solution 1 for JoinMultipartiteSNFCore.multipartite_caseA_odd_count
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:13:22.742591+00:00
-- url     : https://prove2.me/submissions/89fd3489-e344-42ad-a0d1-7c1aded9e0b7


theorem solution (N k r1 r2 s : Nat)
    (hk : k = r1 + r2 + s) (hr2 : r2 ≥ 1) (hN : N ≥ r1 + 2 * (r2 + s)) :
    k + (N - 2 * (r2 + s) - r1) + (s + 1) + (r2 - 1) = N := by
  intros
  first | omega | decide | grind
#print axioms solution

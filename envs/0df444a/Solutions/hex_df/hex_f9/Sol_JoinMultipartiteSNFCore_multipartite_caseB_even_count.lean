-- Prove2me | solution 1 for JoinMultipartiteSNFCore.multipartite_caseB_even_count
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:13:15.469332+00:00
-- url     : https://prove2.me/submissions/ebd7510a-f954-4c70-a02d-a3259b0d8bbc


theorem solution (N k r1 s : Nat)
    (hk : k = r1 + s) (hs : s ≥ 2) (hN : N ≥ r1 + 2 * s) :
    (k - 1) + (N - 2 * s - r1 + 2) + (s - 2) + 1 = N := by
  intros
  first | omega | decide | grind
#print axioms solution

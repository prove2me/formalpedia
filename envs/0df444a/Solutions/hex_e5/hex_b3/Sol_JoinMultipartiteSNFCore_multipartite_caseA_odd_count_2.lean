-- Prove2me | solution 2 for JoinMultipartiteSNFCore.multipartite_caseA_odd_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:14:59.458977+00:00
-- url     : https://prove2.me/submissions/2efd09c3-aa9d-4a48-89b0-f276b433551e

theorem solution (N k r1 r2 s : Nat)
    (hk : k = r1 + r2 + s) (hr2 : r2 ≥ 1) (hN : N ≥ r1 + 2 * (r2 + s)) :
    k + (N - 2 * (r2 + s) - r1) + (s + 1) + (r2 - 1) = N := by
  omega

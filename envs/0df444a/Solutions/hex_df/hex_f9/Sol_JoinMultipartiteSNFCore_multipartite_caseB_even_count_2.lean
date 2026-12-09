-- Prove2me | solution 2 for JoinMultipartiteSNFCore.multipartite_caseB_even_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:15:44.168544+00:00
-- url     : https://prove2.me/submissions/c4b225fe-ea90-4647-ac57-aeb4f10f3169

theorem solution (N k r1 s : Nat)
    (hk : k = r1 + s) (hs : s ≥ 2) (hN : N ≥ r1 + 2 * s) :
    (k - 1) + (N - 2 * s - r1 + 2) + (s - 2) + 1 = N := by
  omega

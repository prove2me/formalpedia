-- Prove2me | solution 2 for F129LineJoinMultipartiteCore.cone_LQ_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:38:33.478486+00:00
-- url     : https://prove2.me/submissions/5a712d89-ab10-4e65-80e3-32f2df7a0d7c

theorem solution (n r : Nat) (hr : 2 <= r) :
    (n + r) - (n + r - 2) = 2 := by omega

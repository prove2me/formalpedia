-- Prove2me | solution 1 for F129LineJoinMultipartiteCore.cone_LQ_gap
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T20:28:58.74346+00:00
-- url     : https://prove2.me/submissions/9965214d-1fc3-43e3-b022-e959a97a4733

theorem solution (n r : Nat) (hr : 2 <= r) :
    (n + r) - (n + r - 2) = 2 := by
  omega

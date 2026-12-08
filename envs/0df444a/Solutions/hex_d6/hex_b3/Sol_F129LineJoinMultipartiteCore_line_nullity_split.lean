-- Prove2me | solution 1 for F129LineJoinMultipartiteCore.line_nullity_split
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T20:28:59.235553+00:00
-- url     : https://prove2.me/submissions/24b588b7-64a9-4b36-a2b3-8576aeb26c63

theorem solution (n m : Nat) (h : n <= m) :
    (m - n) + n = m := by
  exact Nat.sub_add_cancel h

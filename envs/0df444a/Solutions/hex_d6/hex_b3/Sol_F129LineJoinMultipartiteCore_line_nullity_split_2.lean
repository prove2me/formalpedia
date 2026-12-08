-- Prove2me | solution 2 for F129LineJoinMultipartiteCore.line_nullity_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:29:47.373076+00:00
-- url     : https://prove2.me/submissions/88d4d3d9-2670-46a2-88bc-ec349695406e

theorem solution (n m : Nat) (h : n <= m) :
    (m - n) + n = m := Nat.sub_add_cancel h

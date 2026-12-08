-- Prove2me | solution 2 for F129LineJoinMultipartiteCore.cone_L_border_eval
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:41:05.389785+00:00
-- url     : https://prove2.me/submissions/3b6ad600-8070-49d6-8f40-56456cc617a5

theorem solution (n r : Int) :
    (n + r - 1) * r - (r - 1) * (n + r) = n := by
  have h1 : (n + r - 1) * r = (n + r) * r - r := by rw [Int.sub_mul, Int.one_mul]
  have h2 : (r - 1) * (n + r) = r * (n + r) - (n + r) := by rw [Int.sub_mul, Int.one_mul]
  have hc : (n + r) * r = r * (n + r) := Int.mul_comm (n + r) r
  rw [h1, h2, hc]
  omega

-- Prove2me | solution 1 for LexTensorStrongSNFCore.lex_clique_lap_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:00:12.672415+00:00
-- url     : https://prove2.me/submissions/5f2b9b9c-8e61-451c-b4fe-003adde3c3c7

theorem solution (d a m : Int) :
    (m * d + m) + m * (-(a + 1)) = m * (d - a) := by
  rw [Int.mul_neg, Int.mul_add, Int.mul_one, Int.mul_sub]
  omega

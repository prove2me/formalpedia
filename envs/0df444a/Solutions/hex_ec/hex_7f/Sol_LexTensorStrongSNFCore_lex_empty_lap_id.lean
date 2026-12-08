-- Prove2me | solution 1 for LexTensorStrongSNFCore.lex_empty_lap_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:00:00.927175+00:00
-- url     : https://prove2.me/submissions/4c948765-bc14-4137-9d64-4fc08ebc591d

theorem solution (d a m : Int) :
    m * d + m * (-a) = m * (d - a) := by
  rw [Int.mul_neg, Int.mul_sub]
  omega

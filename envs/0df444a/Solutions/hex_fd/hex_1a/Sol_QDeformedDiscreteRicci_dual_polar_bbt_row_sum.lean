-- Prove2me | solution 1 for QDeformedDiscreteRicci.dual_polar_bbt_row_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:10:53.820454+00:00
-- url     : https://prove2.me/submissions/5a4ff0c7-9df3-46e6-8d59-9b341ab5a57b

theorem solution (b1 q : Int) :
    b1 + b1 * q = b1 * (q + 1) := by
  rw [Int.mul_add, Int.mul_one, Int.add_comm]

-- Prove2me | solution 2 for QuantumEpigenetics.T25_zeno_rebirth_gap_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:05:15.9671+00:00
-- url     : https://prove2.me/submissions/01b2e6a3-b96c-4551-aac7-1e483de6dfd6

theorem solution (m w : Int) (hm : 0 < m) (hgt : m < w) :
    2 * (m * m) < m * m + w * w := by
  have hpos : 0 < (w - m) * (w + m) := Int.mul_pos (by omega) (by omega)
  have hid : (w - m) * (w + m) = w * w - m * m := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm m w]
    omega
  omega

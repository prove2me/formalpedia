-- Prove2me | solution 1 for QuantumEpigenetics.T25_zeno_rebirth_gap_positive
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:04:30.237626+00:00
-- url     : https://prove2.me/submissions/c387f514-3ca3-4cb5-bf6e-545ecb28b645


theorem solution (m w : Int) (hm : 0 < m) (hgt : m < w) :
    2 * (m * m) < m * m + w * w := by
  have h1 : m * m < m * w := Int.mul_lt_mul_of_pos_left hgt hm
  have h2 : m * w < w * w := Int.mul_lt_mul_of_pos_right hgt (by omega)
  omega

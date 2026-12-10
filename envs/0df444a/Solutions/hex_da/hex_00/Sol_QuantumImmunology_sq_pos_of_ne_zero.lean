-- Prove2me | solution 1 for QuantumImmunology.sq_pos_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:23:12.945304+00:00
-- url     : https://prove2.me/submissions/3b52eeb1-3ff1-457a-8bc4-2d9fc6d63821

theorem solution (x : Int) (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Int.mul_pos h h
  · have h1 : 0 < -x := by omega
    have h2 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← h2]
    exact Int.mul_pos h1 h1

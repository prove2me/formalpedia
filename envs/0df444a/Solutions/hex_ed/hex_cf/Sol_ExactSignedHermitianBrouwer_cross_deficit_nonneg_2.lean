-- Prove2me | solution 2 for ExactSignedHermitianBrouwer.cross_deficit_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:05:17.523274+00:00
-- url     : https://prove2.me/submissions/f209af1a-5bb9-441c-9e21-5776bfe47b93

theorem solution (D q p : Int)
    (hq0 : 0 <= q) (hq : 2 * q <= D) (hp0 : 0 <= p) (hp : 2 * p <= D) :
    2 * q * p <= D * min q p := by
  by_cases hqp : q <= p
  · rw [Int.min_eq_left hqp]
    have h1 : 2 * p * q <= D * q := Int.mul_le_mul_of_nonneg_right hp hq0
    have h2 : 2 * q * p = 2 * p * q := by
      rw [Int.mul_assoc, Int.mul_comm q p, ← Int.mul_assoc]
    omega
  · have hpq : p <= q := by omega
    rw [Int.min_eq_right hpq]
    exact Int.mul_le_mul_of_nonneg_right hq hp0

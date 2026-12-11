-- Prove2me | solution 1 for UnitaryMultFiniteFree.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:10:25.13015+00:00
-- url     : https://prove2.me/submissions/68d6bbf5-a1d4-4bf3-96ad-f49c712bb31b


theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    rw [Int.neg_mul_neg] at this
    exact this

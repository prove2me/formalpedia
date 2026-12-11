-- Prove2me | solution 1 for QuantumEpigenetics.sq_pos_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:58:31.271472+00:00
-- url     : https://prove2.me/submissions/b71b2fcd-6007-486d-8ee7-c590a3322a2f

theorem solution (x : Int) (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Int.mul_pos h h
  · have h1 : 0 < -x := by omega
    have h2 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← h2]
    exact Int.mul_pos h1 h1

-- Prove2me | solution 2 for QuantumEnzymeCatalysis.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:59:12.648978+00:00
-- url     : https://prove2.me/submissions/3bddb6a3-c20d-4b65-9eeb-19a2ea8e7b86

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have eq1 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← eq1]
    exact Int.mul_nonneg h' h'

-- Prove2me | solution 2 for BrauerEPRMatching.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:54:56.903407+00:00
-- url     : https://prove2.me/submissions/76f7f46d-3f99-4570-932c-49decbce0a80

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := Int.neg_nonneg_of_nonpos hx
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [heq] at hmul
    exact hmul

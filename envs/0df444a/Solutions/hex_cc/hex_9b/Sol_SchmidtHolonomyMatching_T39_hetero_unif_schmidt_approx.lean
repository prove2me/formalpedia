-- Prove2me | solution 1 for SchmidtHolonomyMatching.T39_hetero_unif_schmidt_approx
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:41:28.146231+00:00
-- url     : https://prove2.me/submissions/12b6d8e0-b295-4222-b7fd-98e71e6444eb

theorem solution (r A B C : Int)
    (hr : 1 ≤ r) (_hA : 0 ≤ A) (_hB : 0 ≤ B) (_hC : 0 ≤ C) (hAC : C ≤ (r - 1) * A) :
    r * (A + B + C) ≤ (2 * r - 1) * (A + B) ∨
    r * (A + B + C) ≤ (2 * r - 1) * (A + C) := by
  rcases Int.le_total C B with h | h
  · left
    have hmul : 0 ≤ (r - 1) * (B - C) := Int.mul_nonneg (by omega) (by omega)
    have hid :
        (2 * r - 1) * (A + B) - r * (A + B + C)
        = ((r - 1) * A - C) + (r - 1) * (B - C) := by
      simp only [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_assoc]
      omega
    omega
  · right
    have hmul : 0 ≤ r * (C - B) := Int.mul_nonneg (by omega) (by omega)
    have hid :
        (2 * r - 1) * (A + C) - r * (A + B + C)
        = ((r - 1) * A - C) + r * (C - B) := by
      simp only [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_assoc]
      omega
    omega

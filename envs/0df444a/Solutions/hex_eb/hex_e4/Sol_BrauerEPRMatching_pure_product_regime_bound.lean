-- Prove2me | solution 1 for BrauerEPRMatching.pure_product_regime_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:00:58.089057+00:00
-- url     : https://prove2.me/submissions/249dccb3-74af-4fcf-b3d2-8bf64c003f47

theorem solution (d r_num r_den : Int)
    (hd : 2 ≤ d) (hr : r_num * (d + 1) ≤ r_den) :
    (d + 1) * (r_den + (d - 1) * r_num) ≤ 2 * d * r_den := by
  have h1 : (d + 1) * (r_den + (d - 1) * r_num)
      = (d + 1) * r_den + (d - 1) * (r_num * (d + 1)) := by
    rw [Int.mul_add]
    have ha : (d + 1) * ((d - 1) * r_num) = (d - 1) * (r_num * (d + 1)) := by
      rw [← Int.mul_assoc, Int.mul_comm (d + 1) (d - 1), Int.mul_assoc, Int.mul_comm (d + 1) r_num]
    rw [ha]
  have hd1 : 0 ≤ d - 1 := by omega
  have hmul : (d - 1) * (r_num * (d + 1)) ≤ (d - 1) * r_den := by
    have hdiff := Int.mul_nonneg hd1 (show 0 ≤ r_den - r_num * (d + 1) by omega)
    rw [Int.mul_sub] at hdiff
    omega
  have hsum : (d + 1) * r_den + (d - 1) * r_den = 2 * d * r_den := by
    rw [← Int.add_mul]
    have : d + 1 + (d - 1) = 2 * d := by omega
    rw [this]
  omega

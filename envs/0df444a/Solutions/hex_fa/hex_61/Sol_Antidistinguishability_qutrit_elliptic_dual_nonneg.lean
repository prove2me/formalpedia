-- Prove2me | solution 1 for Antidistinguishability.qutrit_elliptic_dual_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T17:50:12.965173+00:00
-- url     : https://prove2.me/submissions/f62eac1e-be3d-4cf3-9236-87c896213f75

import Theorems.hex_91.hex_05.Thm_Antidistinguishability_qutrit_elliptic_lagrange_identity

namespace Antidistinguishability

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact Int.mul_nonneg hneg hneg

end Antidistinguishability

open Antidistinguishability in
theorem solution (a b c t1 t2 u0 u1 u2 : Int)
    (ht1 : 0 < t1) (ht2 : 0 < t2)
    (hellip : b * b * t2 + c * c * t1 ≤ a * a * t1 * t2)
    (horth : a * u0 + b * u1 + c * u2 = 0) :
    0 ≤ (a * a * t1 * t2) * (t1 * (u1 * u1) + t2 * (u2 * u2) - u0 * u0) := by
  have hlag := qutrit_elliptic_lagrange_identity b c t1 t2 u1 u2
  have hsq : 0 ≤ (b * t2 * u2 - c * t1 * u1) * (b * t2 * u2 - c * t1 * u1) :=
    int_sq_nonneg _
  have hcauchy : t1 * t2 * ((b * u1 + c * u2) * (b * u1 + c * u2))
      ≤ (b * b * t2 + c * c * t1) * (t1 * (u1 * u1) + t2 * (u2 * u2)) := by
    omega
  have hbu : b * u1 + c * u2 = -(a * u0) := by omega
  have hau0 : (b * u1 + c * u2) * (b * u1 + c * u2) = a * a * (u0 * u0) := by
    rw [hbu, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    ac_rfl
  have hu_nonneg : 0 ≤ t1 * (u1 * u1) + t2 * (u2 * u2) := by
    have p1 := Int.mul_nonneg (Int.le_of_lt ht1) (int_sq_nonneg u1)
    have p2 := Int.mul_nonneg (Int.le_of_lt ht2) (int_sq_nonneg u2)
    omega
  have hmon : (b * b * t2 + c * c * t1) * (t1 * (u1 * u1) + t2 * (u2 * u2))
      ≤ (a * a * t1 * t2) * (t1 * (u1 * u1) + t2 * (u2 * u2)) :=
    Int.mul_le_mul_of_nonneg_right hellip hu_nonneg
  have hcomb : t1 * t2 * (a * a * (u0 * u0))
      ≤ (a * a * t1 * t2) * (t1 * (u1 * u1) + t2 * (u2 * u2)) := by
    rw [hau0] at hcauchy
    exact Int.le_trans hcauchy hmon
  have heq1 : t1 * t2 * (a * a * (u0 * u0)) = (a * a * t1 * t2) * (u0 * u0) := by ac_rfl
  have heq2 : (a * a * t1 * t2) * (t1 * (u1 * u1) + t2 * (u2 * u2) - u0 * u0)
      = (a * a * t1 * t2) * (t1 * (u1 * u1) + t2 * (u2 * u2)) - (a * a * t1 * t2) * (u0 * u0) :=
    Int.mul_sub _ _ _
  rw [heq2]
  rw [heq1] at hcomb
  omega

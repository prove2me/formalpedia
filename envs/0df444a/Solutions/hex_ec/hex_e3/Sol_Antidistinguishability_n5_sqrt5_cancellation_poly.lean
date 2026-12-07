-- Prove2me | solution 1 for Antidistinguishability.n5_sqrt5_cancellation_poly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T17:49:16.178355+00:00
-- url     : https://prove2.me/submissions/5ba4910b-4724-4692-a5d1-e16f659f85b3

namespace Antidistinguishability

private theorem int_sq_add (x y : Int) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hcm : y * x = x * y := by ac_rfl
  omega

end Antidistinguishability

open Antidistinguishability in
theorem solution (t : Int) :
    t * t * ((t + 1) * (t + 1)) + t * t - (t + 1) * (t + 1)
      = (t * t * t * t) + 2 * (t * t * t) + t * t - 2 * t - 1 := by
  rw [int_sq_add t 1]
  have hone1 : t * 1 = t := Int.mul_one _
  have hone2 : (1 : Int) * 1 = 1 := rfl
  rw [hone1, hone2, Int.mul_add, Int.mul_add]
  have ha : t * t * (t * t) = t * t * t * t := by ac_rfl
  have hb : t * t * (2 * t) = 2 * (t * t * t) := by ac_rfl
  have hc : t * t * 1 = t * t := Int.mul_one _
  rw [ha, hb, hc]
  omega

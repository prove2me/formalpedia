-- Prove2me | solution 1 for Antidistinguishability.n5_minpoly_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T17:49:02.236621+00:00
-- url     : https://prove2.me/submissions/cd85c292-0f5b-4692-9a47-dff7e8080dd9

namespace Antidistinguishability

private theorem int_sq_add (x y : Int) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hcm : y * x = x * y := by ac_rfl
  omega

end Antidistinguishability

open Antidistinguishability in
theorem solution (t : Int) :
    (t * t * t * t) + 2 * (t * t * t) + t * t - 2 * t - 1
      = (t * t + t + 1) * (t * t + t + 1) - 2 * ((t + 1) * (t + 1)) := by
  rw [int_sq_add (t * t + t) 1, int_sq_add (t * t) t, int_sq_add t 1]
  have ha : (t * t) * (t * t) = t * t * t * t := by ac_rfl
  have hb : (t * t) * t = t * t * t := by ac_rfl
  have hc : (t * t + t) * 1 = t * t + t := Int.mul_one _
  have hd : t * 1 = t := Int.mul_one _
  have he : (1 : Int) * 1 = 1 := rfl
  rw [ha, hb, hc, hd, he]
  omega

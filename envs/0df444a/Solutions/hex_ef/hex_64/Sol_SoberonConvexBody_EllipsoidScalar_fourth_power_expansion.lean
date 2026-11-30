-- Prove2me | solution 1 for SoberonConvexBody.EllipsoidScalar.fourth_power_expansion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:32:00.110829+00:00
-- url     : https://prove2.me/submissions/78418f5f-e500-476a-9c8e-7d17abbb0304

import Mathlib
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Theorems.hex_9b.hex_84.Thm_SoberonConvexBody_EllipsoidScalar_positiveRoot_equation
import Theorems.hex_97.hex_d5.Thm_SoberonConvexBody_EllipsoidScalar_root_sq_error

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.EllipsoidScalar
namespace SoberonConvexBody.EllipsoidScalar
theorem _root_.solution (a b c d : Real) (hd : 0 ≤ d) (hsmall : d ≤ 1/100)
    (ha : |a-1| ≤ d) (hb : |b| ≤ d) (hc0 : 0 ≤ c) (hc : c ≤ d^2) :
    |positiveRoot a b c ^ 4 - (3-2*a-4*b)| ≤ 200*d^2 := by
  let rho := positiveRoot a b c
  obtain ⟨hx, hs⟩ := root_sq_error a b c d hd hsmall ha hb hc0 hc
  change |rho^2-1| ≤ 9*d at hx
  change |rho-1| ≤ 9*d at hs
  have ha' := abs_le.mp ha
  have hdsq : d^2 ≤ d := by
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hsmall)]
  have heq := positiveRoot_equation a b c (by linarith : 0 < a) (by linarith : c < 1)
  change a*rho^2+2*b*rho+c=1 at heq
  have hid : rho^4-(3-2*a-4*b) =
      (rho^2-1)^2 - 2*(a-1)*(rho^2-1) - 4*b*(rho-1) - 2*c := by
    nlinarith [heq]
  have hx2 : (rho^2-1)^2 ≤ 81*d^2 := by
    have hh := mul_le_mul hx hx (abs_nonneg _) (by positivity : 0 ≤ 9*d)
    rw [← pow_two, sq_abs] at hh
    nlinarith
  have hax : |2*(a-1)*(rho^2-1)| ≤ 18*d^2 := by
    have hh := mul_le_mul ha hx (abs_nonneg _) hd
    rw [abs_mul, abs_mul]
    norm_num
    nlinarith
  have hbs : |4*b*(rho-1)| ≤ 36*d^2 := by
    have hh := mul_le_mul hb hs (abs_nonneg _) hd
    rw [abs_mul, abs_mul]
    norm_num
    nlinarith
  have h1 := abs_le.mp hax
  have h2 := abs_le.mp hbs
  rw [hid, abs_le]
  have hx2_nonneg : 0 ≤ (rho^2-1)^2 := sq_nonneg _
  constructor <;> linarith [hx2, hx2_nonneg, h1, h2, hc0, hc]
end SoberonConvexBody.EllipsoidScalar

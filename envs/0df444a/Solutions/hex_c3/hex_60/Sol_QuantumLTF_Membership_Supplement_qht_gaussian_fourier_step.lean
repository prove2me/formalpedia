-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_gaussian_fourier_step
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T21:20:58.639715+00:00
-- url     : https://prove2.me/submissions/e69ec67a-ba4a-4c88-828a-a1f8f073581c

import Mathlib
open MeasureTheory
open scoped FourierTransform
set_option autoImplicit false

theorem solution (A B C : ℂ) (hA : 0 < A.re) (y : ℝ) :
    𝓕 (fun x : ℝ =>
      Complex.exp (-(Real.pi:ℂ)*A*x^2+2*(Real.pi:ℂ)*B*x+C)) y =
      (1 / A^(1/2:ℂ)) * Complex.exp (-(Real.pi:ℂ)/A*((y:ℂ)+Complex.I*B)^2+C) := by
  let f (x : ℝ) := Complex.exp (-(Real.pi:ℂ)*A*x^2+2*(Real.pi:ℂ)*B*x)
  have he : (fun x : ℝ => Complex.exp (-(Real.pi:ℂ)*A*x^2+2*(Real.pi:ℂ)*B*x+C)) =
      fun x => f x * Complex.exp C := by
    funext x
    exact Complex.exp_add _ _
  rw [he, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul,← mul_assoc,integral_mul_const]
  have hfint :
      (∫ v : ℝ, Complex.exp (↑(-2*Real.pi*v*y)*Complex.I)*f v) = 𝓕 f y := by
    simpa only [smul_eq_mul] using (Real.fourier_real_eq_integral_exp_smul f y).symm
  have H := congrFun (fourier_gaussian_pi' hA B) y
  change 𝓕 f y = _ at H
  rw [hfint,H,mul_assoc,← Complex.exp_add]

-- Prove2me | Theorems.hex_0a.hex_86.Thm_QuantumLTF_Membership_Supplement_qht_gaussian_derivative_envelope
-- name    : QuantumLTF.Membership.Supplement.qht_gaussian_derivative_envelope
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T21:48:28.461499+00:00
-- url     : https://prove2.me/theorems/0a866c06-9363-5783-9568-6bd847fa7ddf
-- title:
--   Uniform Gaussian envelope for normalized generating-function coefficients
-- statement:
--   Cauchy’s derivative bound on the unit circle contributes the factorial. Completing the square absorbs the linear term in the real spatial variable, uniformly in the generating parameter.
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
set_option autoImplicit false

theorem QuantumLTF.Membership.Supplement.qht_gaussian_derivative_envelope {a b d : ℂ} {u L : ℝ} (hu : 0 < u)
    (ha : u ≤ a.re) (hb : ‖b‖ ≤ L) (hd : ‖d‖ ≤ L) (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (fun z : ℂ => Complex.exp (-(a*(x:ℂ)^2)+b*x*z+d*z^2)) 0 /
      (Real.sqrt (k.factorial:ℝ):ℂ)‖ ≤
      Real.sqrt (k.factorial:ℝ)*Real.exp (L+L^2/(2*u))*Real.exp (-(u/2)*x^2) := by sorry

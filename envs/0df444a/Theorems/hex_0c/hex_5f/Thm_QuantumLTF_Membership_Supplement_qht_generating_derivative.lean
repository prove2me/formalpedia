-- Prove2me | Theorems.hex_0c.hex_5f.Thm_QuantumLTF_Membership_Supplement_qht_generating_derivative
-- name    : QuantumLTF.Membership.Supplement.qht_generating_derivative
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T21:18:13.206629+00:00
-- url     : https://prove2.me/theorems/0c5fe055-61b3-5af3-913d-020e3638a967
-- title:
--   Derivatives of the Hermite generating function
-- statement:
--   For a complex parameter and a complex evaluation point, the derivative of order k of the probabilists’ Hermite generating exponential is the same exponential multiplied by the degree-k Hermite polynomial evaluated at the translated parameter. This identity connects Gaussian generating functions to individual oscillator states.
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

theorem QuantumLTF.Membership.Supplement.qht_generating_derivative (k : ℕ) (v s : ℂ) :
    iteratedDeriv k (fun z : ℂ => Complex.exp (v*z-z^2/2)) s =
      ((Polynomial.hermite k).map (Int.castRingHom ℂ)).eval (v-s) * Complex.exp (v*s-s^2/2) := by sorry

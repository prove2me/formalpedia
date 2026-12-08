-- Prove2me | Theorems.hex_45.hex_a8.Thm_HKOT23_FiniteDecoder_rational_projector_division
-- name    : HKOT23.FiniteDecoder.rational_projector_division
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T18:57:52.897549+00:00
-- url     : https://prove2.me/theorems/45a8debf-9716-5c1a-b64e-8e5b62733c86
-- title:
--   Gaussian integer projector rounding by positive division
-- statement:
--   For a complex vector whose coordinates are Gaussian integers over a common positive denominator, truncating each real and imaginary component of its rank-one projector to f fractional bits is exactly signed integer division after scaling the Gaussian integer numerator. The resulting integer real parts are symmetric and imaginary parts are antisymmetric.
-- source:
--   Haah et al., https://arxiv.org/abs/2302.14066, Appendix C (finite-arithmetic implementation lemma)

import Mathlib
set_option autoImplicit false

theorem HKOT23.FiniteDecoder.rational_projector_division {d : ℕ} (f denominator : ℕ) (hd : 0 < denominator)
    (re im : Fin d → ℤ) :
    let x (i : Fin d) : ℂ := ((re i : ℂ) + (im i : ℂ)*Complex.I)/(denominator : ℂ)
    let chop (a : ℝ) : ℤ := if a < 0 then -⌊(2:ℝ)^f*(-a)⌋ else ⌊(2:ℝ)^f*a⌋
    let divRound (a : ℤ) := if a < 0 then -((2 : ℤ)^f * (-a) / ((denominator^2 : ℕ) : ℤ))
      else (2 : ℤ)^f * a / ((denominator^2 : ℕ) : ℤ)
    let R (i j : Fin d) := divRound (re i * re j + im i * im j)
    let S (i j : Fin d) := divRound (im i * re j - re i * im j)
    (∀ i j, R i j = chop (x i * star (x j)).re ∧
      S i j = chop (x i * star (x j)).im) ∧
    (∀ i j, R i j = R j i) ∧ (∀ i j, S i j = -S j i) := by sorry

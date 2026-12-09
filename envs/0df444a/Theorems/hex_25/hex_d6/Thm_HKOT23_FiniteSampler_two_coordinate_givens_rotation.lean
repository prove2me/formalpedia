-- Prove2me | Theorems.hex_25.hex_d6.Thm_HKOT23_FiniteSampler_two_coordinate_givens_rotation
-- name    : HKOT23.FiniteSampler.two_coordinate_givens_rotation
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T01:14:37.075362+00:00
-- url     : https://prove2.me/theorems/25d6fdc0-a73a-5304-8038-8dae47dfbee9
-- title:
--   Special unitary elimination on two complex coordinates
-- statement:
--   For any two complex amplitudes there is an exactly unitary two-coordinate rotation of determinant one that leaves their joint norm in the first coordinate and zeros the second.
-- source:
--   Finite tomography implementation for Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib
open Matrix Complex
open scoped ComplexConjugate

theorem HKOT23.FiniteSampler.two_coordinate_givens_rotation (a b : ℂ) :
    ∃ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      U.val *ᵥ ![a,b] = ![(Real.sqrt (Complex.normSq a+Complex.normSq b) : ℂ),0] := by
  sorry

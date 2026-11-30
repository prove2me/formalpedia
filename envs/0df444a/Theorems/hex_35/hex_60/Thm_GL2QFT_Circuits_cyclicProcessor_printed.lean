-- Prove2me | Theorems.hex_35.hex_60.Thm_GL2QFT_Circuits_cyclicProcessor_printed
-- name    : GL2QFT.Circuits.cyclicProcessor_printed
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T07:08:25.912472+00:00
-- url     : https://prove2.me/theorems/35602488-17ef-54fc-b929-145d3080d76c
-- title:
--   Uniform printers for reversible clock arithmetic and its inverse
-- statement:
--   Print the explicit clock arithmetic circuit and its exact adjoint in polynomial time from the register widths and modulus. Verify the adjoint on the entire physical register.
-- source:
--   A. Kitaev, Quantum measurements and the Abelian Stabilizer Problem, arXiv:quant-ph/9511026. Reversible arithmetic compiler adapted from dmitry’s accepted Prove2Me proofs of qftModN_post_arith_poly and qftModN_roundDiv_c6_poly.

import Definitions.hex_98.hex_8d.Def_GL2QFT_Circuits_CyclicProcessor
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem GL2QFT.Circuits.cyclicProcessor_printed (hi : Bool) :
    printed (ClockArith.circuit hi) ∧ printed (fun w t N => circInv (ClockArith.circuit hi w t N)) ∧
      ∀ w t N, circUnitary (circInv (ClockArith.circuit hi w t N))=(circUnitary (ClockArith.circuit hi w t N))ᴴ := by sorry

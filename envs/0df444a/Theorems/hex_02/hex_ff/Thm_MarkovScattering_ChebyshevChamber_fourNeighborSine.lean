-- Prove2me | Theorems.hex_02.hex_ff.Thm_MarkovScattering_ChebyshevChamber_fourNeighborSine
-- name    : MarkovScattering.ChebyshevChamber.fourNeighborSine
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:21:06.776981+00:00
-- url     : https://prove2.me/theorems/02ff888d-c153-45f0-8746-1a078bf1c1d6
-- title:
--   Four-neighbor sine factor in a Chebyshev chamber expansion
-- statement:
--   A product of two sine modes is an eigenfunction of the sum of the four axial shifts, with eigenvalue twice the sum of the two cosines of the frequency increments. On the Chebyshev node grid, this factor enters the alternative chamber numerator expansion.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/1c4f2600b239a3ece4ffc420829539d973aacb93/MarkovScattering/ChebyshevChamberStencil.lean#L6-L12

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

theorem MarkovScattering.ChebyshevChamber.fourNeighborSine
    (x y u v : ℝ) :
    Real.sin (x + u) * Real.sin y + Real.sin (x - u) * Real.sin y +
      Real.sin x * Real.sin (y + v) + Real.sin x * Real.sin (y - v) =
    (2 * Real.cos u + 2 * Real.cos v) * Real.sin x * Real.sin y := by sorry

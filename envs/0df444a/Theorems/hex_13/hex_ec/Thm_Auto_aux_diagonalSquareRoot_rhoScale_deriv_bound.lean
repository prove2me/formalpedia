-- Prove2me | Theorems.hex_13.hex_ec.Thm_Auto_aux_diagonalSquareRoot_rhoScale_deriv_bound
-- name    : Auto.aux_diagonalSquareRoot_rhoScale_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:45:08.922418+00:00
-- url     : https://prove2.me/theorems/13ec5f5d-30e3-5df6-92bc-2ded56c531b3
-- title:
--   Auto: aux diagonal Square Root rho Scale deriv bound
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this transports the kernel derivative bound through
--   the positive rescaling.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9250-L9266
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9250-L9266

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_diagonalSquareRoot_rhoScale_deriv_bound {r x : ℝ} (hr : 0 < r) :
    |deriv (aux_diagonalSquareRoot_rhoScale r) x| ≤
      C_gaussianBumpDecay 1 2 * r⁻¹ * scaledBracketBump 2 r x := by sorry

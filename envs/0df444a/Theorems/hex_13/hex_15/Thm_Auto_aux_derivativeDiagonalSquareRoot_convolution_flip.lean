-- Prove2me | Theorems.hex_13.hex_15.Thm_Auto_aux_derivativeDiagonalSquareRoot_convolution_flip
-- name    : Auto.aux_derivativeDiagonalSquareRoot_convolution_flip
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:53.237837+00:00
-- url     : https://prove2.me/theorems/13154d20-52fb-4d8d-ad4a-b91babbc2a7b
-- title:
--   Auto: aux derivative Diagonal Square Root convolution flip
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_differentiable`, this flips the real convolution to put the
--   derivative on the scaled square-root Gaussian kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9390-L9397
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9390-L9397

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

theorem Auto.aux_derivativeDiagonalSquareRoot_convolution_flip (s r x : ℝ) :
    (∫ y : ℝ, gaussianRescale s (x - y) * aux_diagonalSquareRoot_rhoScale r y) =
      ∫ y : ℝ, gaussianRescale s y * aux_diagonalSquareRoot_rhoScale r (x - y) := by sorry

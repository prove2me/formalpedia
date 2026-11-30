-- Prove2me | Theorems.hex_31.hex_5d.Thm_Auto_aux_gaussianEstimate_iteratedDeriv
-- name    : Auto.aux_gaussianEstimate_iteratedDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:51:05.771865+00:00
-- url     : https://prove2.me/theorems/315d322e-c971-434f-93cc-04dfcbbd47b1
-- title:
--   Auto: aux gaussian Estimate iterated Deriv
-- statement:
--   For `Auto.gaussianEstimate`, this is the explicit formula for
--    iterated derivatives
--   of the reciprocal Gaussian.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10439-L10482
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10439-L10482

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

theorem Auto.aux_gaussianEstimate_iteratedDeriv (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ => Real.exp (Real.pi * y ^ 2)) x =
      aux_gaussianEstimate_polynomial n x * Real.exp (Real.pi * x ^ 2) := by sorry

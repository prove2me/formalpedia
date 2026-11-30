-- Prove2me | Theorems.hex_33.hex_6c.Thm_Auto_aux_derivativeDiagonalSquareRoot_gaussianRescale_integrable
-- name    : Auto.aux_derivativeDiagonalSquareRoot_gaussianRescale_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:53.408379+00:00
-- url     : https://prove2.me/theorems/336c2e36-f55e-4660-9aec-14de4de791b6
-- title:
--   Auto: aux derivative Diagonal Square Root gaussian Rescale integrable
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_differentiable`, this extracts integrability of a positive
--   Gaussian rescaling from its Wiener-space membership.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9375-L9381
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9375-L9381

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

theorem Auto.aux_derivativeDiagonalSquareRoot_gaussianRescale_integrable {s : ℝ} (hs : 0 < s) :
    Integrable (gaussianRescale s) := by sorry

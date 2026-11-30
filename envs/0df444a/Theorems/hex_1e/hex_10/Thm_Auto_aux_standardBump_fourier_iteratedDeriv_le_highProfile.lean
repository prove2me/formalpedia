-- Prove2me | Theorems.hex_1e.hex_10.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_le_highProfile
-- name    : Auto.aux_standardBump_fourier_iteratedDeriv_le_highProfile
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:36.768872+00:00
-- url     : https://prove2.me/theorems/1e1086de-04d6-4a80-affd-b2e124ca2c41
-- title:
--   Auto: aux standard Bump fourier iterated Deriv le high Profile
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this is the quantitative high-order
--   derivative profile of the Fourier transform of the standard bump.  Lower orders are improved by
--   separate auxiliaries before the final Leibniz estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3481-L3515
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3481-L3515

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

theorem Auto.aux_standardBump_fourier_iteratedDeriv_le_highProfile (N : ℕ) (xi : ℝ) :
    ‖iteratedDeriv N
      (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))) xi‖ ≤
      (2 : ℝ) ^ (N * (N + 1) / 2 + 5 * N + 6) := by sorry

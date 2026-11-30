-- Prove2me | Theorems.hex_16.hex_20.Thm_Auto_aux_standardBump_small_factor_eq_sinc
-- name    : Auto.aux_standardBump_small_factor_eq_sinc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:22.646329+00:00
-- url     : https://prove2.me/theorems/16200f00-cb17-5ed0-a3c5-85ad028e59b1
-- title:
--   Auto: aux standard Bump small factor eq sinc
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   expresses each normalized short-interval Fourier factor as a sinc factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L434-L467
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L434-L467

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

theorem Auto.aux_standardBump_small_factor_eq_sinc (i : ℕ) (x : ℝ) :
    (2 : ℝ) ^ (i + 2) *
        aux_intervalIndicatorFourier ((2 : ℝ) ^ (-(i : ℤ) - 3)) x =
      Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) := by sorry

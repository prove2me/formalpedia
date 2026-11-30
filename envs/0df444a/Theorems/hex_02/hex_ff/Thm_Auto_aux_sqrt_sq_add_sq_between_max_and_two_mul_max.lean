-- Prove2me | Theorems.hex_02.hex_ff.Thm_Auto_aux_sqrt_sq_add_sq_between_max_and_two_mul_max
-- name    : Auto.aux_sqrt_sq_add_sq_between_max_and_two_mul_max
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:42:43.89806+00:00
-- url     : https://prove2.me/theorems/02ff4b6d-0ca1-5d99-82a1-e53b0d5c329a
-- title:
--   Auto: aux sqrt sq add sq between max and two mul max
-- statement:
--   This auxiliary scale comparison controls the Euclidean combination of two positive scales by
--   their pointwise maximum.  It is used to compare the first orientation's `s`-multiplier scales
--   with the two maximum sequences in the explicit multiset.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L849-L879
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L849-L879

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_sqrt_sq_add_sq_between_max_and_two_mul_max {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max x y ≤ Real.sqrt (x ^ 2 + y ^ 2) ∧
      Real.sqrt (x ^ 2 + y ^ 2) ≤ 2 * max x y := by sorry

-- Prove2me | Theorems.hex_21.hex_56.Thm_Auto_aux_reduction_one_third_times_bump_eq
-- name    : Auto.aux_reduction_one_third_times_bump_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:30:35.401413+00:00
-- url     : https://prove2.me/theorems/21568a2e-6c71-572b-9b73-f9c45416e820
-- title:
--   Auto: aux reduction one third times bump eq
-- statement:
--   The (1/3)-power loss lowers the exponent (3/2) to the required
--   (7/6) in the reduction bracket majorant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L902-L926
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L902-L926

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reduction_one_third_times_bump_eq (t x : ℝ) (ht : 0 < t) :
    Real.rpow (1 + t⁻¹ * |x|) (1 / 3 : ℝ) *
      scaledBracketBumpReal (3 / 2 : ℝ) t x =
    scaledBracketBumpReal (7 / 6 : ℝ) t x := by sorry

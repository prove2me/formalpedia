-- Prove2me | Theorems.hex_28.hex_5c.Thm_Auto_aux_reduction_hzero_two_bump
-- name    : Auto.aux_reduction_hzero_two_bump
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:31:31.542615+00:00
-- url     : https://prove2.me/theorems/285c1aab-0b3b-55d9-aadb-88e120bbde90
-- title:
--   Auto: aux reduction hzero two bump
-- statement:
--   A symmetric two-bump convolution estimate at the height-zero exponent.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3258-L3314
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3258-L3314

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

theorem Auto.aux_reduction_hzero_two_bump (x y s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) s (x - p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t (y - p)) ≤
      (2 : ℝ) ^ (6 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) (max s t) (x - y) := by sorry

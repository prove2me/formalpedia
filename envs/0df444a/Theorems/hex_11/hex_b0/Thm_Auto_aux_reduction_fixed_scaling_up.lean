-- Prove2me | Theorems.hex_11.hex_b0.Thm_Auto_aux_reduction_fixed_scaling_up
-- name    : Auto.aux_reduction_fixed_scaling_up
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:22:04.148165+00:00
-- url     : https://prove2.me/theorems/11b0683f-4620-4641-95a3-656ff551fe90
-- title:
--   Auto: aux reduction fixed scaling up
-- statement:
--   Enlarging the argument by √2 can only decrease the (7/6)-bracket bump.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1005-L1019
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1005-L1019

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

theorem Auto.aux_reduction_fixed_scaling_up (s x : ℝ) (hs : 0 < s) :
    scaledBracketBumpReal (7 / 6 : ℝ) s (Real.sqrt 2 * x) ≤
      scaledBracketBumpReal (7 / 6 : ℝ) s x := by sorry

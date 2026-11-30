-- Prove2me | Theorems.hex_3b.hex_e8.Thm_Auto_aux_reduction_hzero_mixed_one
-- name    : Auto.aux_reduction_hzero_mixed_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:29.122827+00:00
-- url     : https://prove2.me/theorems/3be82803-64bb-402c-80ba-60d8d57d3ee6
-- title:
--   Auto: aux reduction hzero mixed one
-- statement:
--   The second mixed-coordinate bracket product is controlled by two slot products.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3492-L3575
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3492-L3575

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

theorem Auto.aux_reduction_hzero_mixed_one (s t w0 w1 : ℝ) (hs : 0 < s) (ht : 0 < t) :
    scaledBracketBumpReal (7 / 6 : ℝ) s (w0 + w1) *
        scaledBracketBumpReal (7 / 6 : ℝ) t w1 ≤
      8 *
        (scaledBracketBumpReal (7 / 6 : ℝ) t (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) s (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) s (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1)) := by sorry

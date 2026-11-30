-- Prove2me | Theorems.hex_21.hex_cc.Thm_Auto_aux_reduction_hzero_bump_triangle
-- name    : Auto.aux_reduction_hzero_bump_triangle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:07.087144+00:00
-- url     : https://prove2.me/theorems/21cc1a18-3697-586a-b283-25486a90565f
-- title:
--   Auto: aux reduction hzero bump triangle
-- statement:
--   A unit-constant bump-triangle split for the two translated kernel factors.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3578-L3594
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3578-L3594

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

theorem Auto.aux_reduction_hzero_bump_triangle (t0 t1 w1 p : ℝ) (ht0 : 0 < t0)
    (ht1 : 0 < t1) :
    scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) ≤
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 w1 +
        scaledBracketBumpReal (7 / 6 : ℝ) t0 w1 *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) := by sorry

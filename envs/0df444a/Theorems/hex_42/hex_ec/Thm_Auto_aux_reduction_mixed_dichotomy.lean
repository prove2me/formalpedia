-- Prove2me | Theorems.hex_42.hex_ec.Thm_Auto_aux_reduction_mixed_dichotomy
-- name    : Auto.aux_reduction_mixed_dichotomy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:30:51.268147+00:00
-- url     : https://prove2.me/theorems/42ec41f4-4117-57cd-8991-06d4d14baacf
-- title:
--   Auto: aux reduction mixed dichotomy
-- statement:
--   The elementary coordinate dichotomy behind the two mixed orientation-zero
--   bracket estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1637-L1652
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1637-L1652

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

theorem Auto.aux_reduction_mixed_dichotomy (w0 w1 : ℝ) :
    |w0 + w1| ≤ 3 * |w1| ∨
      |Real.sqrt 2 * w0| ≤ 3 * |w0 - w1| := by sorry

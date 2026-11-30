-- Prove2me | Theorems.hex_14.hex_93.Thm_Auto_rpow_neg_half_mul_sqrt
-- name    : Auto.rpow_neg_half_mul_sqrt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:53:21.090828+00:00
-- url     : https://prove2.me/theorems/149373a6-24e3-59a5-a73f-01db9d561a1d
-- title:
--   Auto: rpow neg half mul sqrt
-- statement:
--   The Auto construction uses the rpow neg half mul sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L142-L145
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L142-L145

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.rpow_neg_half_mul_sqrt (g : ℝ) (hg : 0 < g) :
    g ^ (-(1 / 2 : ℝ)) * Real.sqrt g = 1 := by sorry

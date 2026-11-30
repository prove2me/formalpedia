-- Prove2me | Theorems.hex_20.hex_fa.Thm_Auto_quarterHeightTsum
-- name    : Auto.quarterHeightTsum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:38.519266+00:00
-- url     : https://prove2.me/theorems/20fada52-7970-494f-b576-503da521cbac
-- title:
--   Auto: quarter Height Tsum
-- statement:
--   The ENNReal geometric tail of a quarter-power dyadic decay is at most eight
--   times its nonnegative coefficient.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L926-L929
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L926-L929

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

theorem Auto.quarterHeightTsum (C : ℝ) (hC : 0 ≤ C) :
    (∑' h : ℕ, ENNReal.ofReal (C * Real.rpow 2 (-((h : ℝ) / 4)))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 3 * C) := by sorry

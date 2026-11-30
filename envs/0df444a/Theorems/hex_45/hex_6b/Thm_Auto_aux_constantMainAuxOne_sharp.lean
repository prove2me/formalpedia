-- Prove2me | Theorems.hex_45.hex_6b.Thm_Auto_aux_constantMainAuxOne_sharp
-- name    : Auto.aux_constantMainAuxOne_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:26:14.265169+00:00
-- url     : https://prove2.me/theorems/456b0674-58bd-4051-be0a-968c3a17c99e
-- title:
--   Auto: aux constant Main Aux One sharp
-- statement:
--   The sharper form of the `mainAuxOne` constant estimate before its final
--   relaxation to a pure power of two.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L682-L695
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L682-L695

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_constantMainAuxOne_sharp {n : ℕ} (hn : 2 ≤ n) :
    C_mainAuxOne n < (1397 / 2048 : ℝ) * (2 : ℝ) ^ 573 := by sorry

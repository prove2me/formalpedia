-- Prove2me | Theorems.hex_3e.hex_43.Thm_Auto_constantLeftBump
-- name    : Auto.constantLeftBump
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:24.910288+00:00
-- url     : https://prove2.me/theorems/3e434637-f26e-4d65-a9a6-5f5377d97cf0
-- title:
--   Auto: constant Left Bump
-- statement:
--   **Lemma (constant $C_{\text{lem:leftbump}}$).**
--
--   $$
--   C_{\text{lem:leftbump}}<\tfrac{33}{64}2^{636}<2^{636}.
--   $$
--
--   See also `Auto.leftBump`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4735-L4761
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4735-L4761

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

theorem Auto.constantLeftBump {n : ℕ} (hn : 2 ≤ n) :
    C_leftBump n < (33 / 64 : ℝ) * (2 : ℝ) ^ 636 := by sorry

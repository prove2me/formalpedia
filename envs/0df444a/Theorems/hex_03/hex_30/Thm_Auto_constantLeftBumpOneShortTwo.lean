-- Prove2me | Theorems.hex_03.hex_30.Thm_Auto_constantLeftBumpOneShortTwo
-- name    : Auto.constantLeftBumpOneShortTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:43:40.953561+00:00
-- url     : https://prove2.me/theorems/033090d1-0081-4bd9-8c68-07d39f9ee251
-- title:
--   Auto: constant Left Bump One Short Two
-- statement:
--   **Lemma (constant $C_{\text{lem:leftbump1\_short2}}$).**
--
--   $$
--   C_{\text{lem:leftbump1\_short2}}
--   <2^{630}.
--   $$
--
--   See also `Auto.leftBumpOneShortTwo`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L8363-L8431
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L8363-L8431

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

theorem Auto.constantLeftBumpOneShortTwo {n : ℕ} (hn : 2 ≤ n) :
    C_leftBumpOneShortTwo n < (2 : ℝ) ^ 630 := by sorry

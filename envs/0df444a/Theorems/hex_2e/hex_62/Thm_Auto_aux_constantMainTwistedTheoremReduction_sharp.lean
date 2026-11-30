-- Prove2me | Theorems.hex_2e.hex_62.Thm_Auto_aux_constantMainTwistedTheoremReduction_sharp
-- name    : Auto.aux_constantMainTwistedTheoremReduction_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:14:55.887801+00:00
-- url     : https://prove2.me/theorems/2e623461-262b-5e3b-bca2-5a80338f58a6
-- title:
--   Auto: aux constant Main Twisted Theorem Reduction sharp
-- statement:
--   The Auto construction uses the aux constant Main Twisted Theorem Reduction sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11361-L11394
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11361-L11394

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

theorem Auto.aux_constantMainTwistedTheoremReduction_sharp {n : ℕ} (hn : 2 ≤ n) :
    C_mainTwistedTheorem n < (7 / 8 : ℝ) * (2 : ℝ) ^ 666 := by sorry

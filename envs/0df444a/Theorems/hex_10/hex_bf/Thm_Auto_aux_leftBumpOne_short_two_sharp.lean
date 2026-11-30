-- Prove2me | Theorems.hex_10.hex_bf.Thm_Auto_aux_leftBumpOne_short_two_sharp
-- name    : Auto.aux_leftBumpOne_short_two_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:14:42.861124+00:00
-- url     : https://prove2.me/theorems/10bf3963-f45d-5204-b027-82aa6f9a9ad9
-- title:
--   Auto: aux left Bump One short two sharp
-- statement:
--   The Auto construction uses the aux left Bump One short two sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11231-L11269
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11231-L11269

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

theorem Auto.aux_leftBumpOne_short_two_sharp {n : ℕ} (hn : 2 ≤ n) :
    C_leftBumpOneShortTwo n <
      (185801 / 262144 : ℝ) * (2 : ℝ) ^ 630 := by sorry

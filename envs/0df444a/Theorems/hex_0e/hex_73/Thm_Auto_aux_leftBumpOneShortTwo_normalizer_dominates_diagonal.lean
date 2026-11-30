-- Prove2me | Theorems.hex_0e.hex_73.Thm_Auto_aux_leftBumpOneShortTwo_normalizer_dominates_diagonal
-- name    : Auto.aux_leftBumpOneShortTwo_normalizer_dominates_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:11:35.087308+00:00
-- url     : https://prove2.me/theorems/0e73212e-a5b7-57dc-a02e-a7035bd5f19f
-- title:
--   Auto: aux left Bump One Short Two normalizer dominates diagonal
-- statement:
--   The Auto construction uses the aux left Bump One Short Two normalizer dominates diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7557-L7577
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7557-L7577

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

theorem Auto.aux_leftBumpOneShortTwo_normalizer_dominates_diagonal :
    8 * (64 * ((2 : ℝ) ^ 14 * C_uniPair)) ^ 2 ≤
      16 * C_leftBumpOneShortTwoAuxiliary ^ 2 * C_thetaTOffcenter := by sorry

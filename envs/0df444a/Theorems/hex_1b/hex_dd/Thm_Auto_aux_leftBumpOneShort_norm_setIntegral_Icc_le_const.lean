-- Prove2me | Theorems.hex_1b.hex_dd.Thm_Auto_aux_leftBumpOneShort_norm_setIntegral_Icc_le_const
-- name    : Auto.aux_leftBumpOneShort_norm_setIntegral_Icc_le_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:09:12.193739+00:00
-- url     : https://prove2.me/theorems/1bddebce-9dae-5313-a926-20d56409bcfc
-- title:
--   Auto: aux left Bump One Short norm set Integral Icc le const
-- statement:
--   The Auto construction uses the aux left Bump One Short norm set Integral Icc le const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6215-L6222
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6215-L6222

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

theorem Auto.aux_leftBumpOneShort_norm_setIntegral_Icc_le_const
    (F : ℝ → ℂ) (A : ℝ) (hA : ∀ t ∈ Icc (1 : ℝ) 2, ‖F t‖ ≤ A) :
    ‖∫ t : ℝ in Icc (1 : ℝ) 2, F t‖ ≤ A := by sorry

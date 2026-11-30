-- Prove2me | Theorems.hex_41.hex_67.Thm_Auto_aux_mainBumpOne_deriv_eq_zero_of_eq_one_on_Icc
-- name    : Auto.aux_mainBumpOne_deriv_eq_zero_of_eq_one_on_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:05:33.511521+00:00
-- url     : https://prove2.me/theorems/4167c54a-886d-5003-aa0f-37deca6d5123
-- title:
--   Auto: aux main Bump One deriv eq zero of eq one on Icc
-- statement:
--   The Auto construction uses the aux main Bump One deriv eq zero of eq one on Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3196-L3211
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3196-L3211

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

theorem Auto.aux_mainBumpOne_deriv_eq_zero_of_eq_one_on_Icc
    (F : ℝ → ℂ) (x : ℝ) (hx : |x| < 1 / 2)
    (hF : ∀ y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), F y = 1) :
    deriv F x = 0 := by sorry

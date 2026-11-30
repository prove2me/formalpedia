-- Prove2me | Theorems.hex_1f.hex_1d.Thm_Auto_aux_leftBumpOneLong_final_scalar
-- name    : Auto.aux_leftBumpOneLong_final_scalar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:12:03.27536+00:00
-- url     : https://prove2.me/theorems/1f1db1c0-fe89-5b17-a4aa-7206849558e8
-- title:
--   Auto: aux left Bump One Long final scalar
-- statement:
--   The Auto construction uses the aux left Bump One Long final scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9291-L9328
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9291-L9328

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

theorem Auto.aux_leftBumpOneLong_final_scalar (n : ℕ) (k : ℤ) :
    let R : ℝ := (2 : ℝ) ^ (-k)
    let C : ℝ := C_thetaPrimitive 2
    let c : ℝ := (16 * C ^ 2)⁻¹ * Real.rpow R (1 / 2 : ℝ)
    4 * (c⁻¹ * C_inductPositiveTermsReductionWhitney n) =
      C_leftBumpOneLong n * Real.rpow 2 ((k : ℝ) / 2) := by sorry

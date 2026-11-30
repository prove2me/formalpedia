-- Prove2me | Theorems.hex_40.hex_a1.Thm_Auto_aux_leftBumpOneLong_tensor_sequence_eq
-- name    : Auto.aux_leftBumpOneLong_tensor_sequence_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:11:51.410185+00:00
-- url     : https://prove2.me/theorems/40a1c807-e2ad-5366-9e24-205d967ec495
-- title:
--   Auto: aux left Bump One Long tensor sequence eq
-- statement:
--   The Auto construction uses the aux left Bump One Long tensor sequence eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9118-L9127
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9118-L9127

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

theorem Auto.aux_leftBumpOneLong_tensor_sequence_eq (psi : SchwartzMap ℝ ℝ)
    (c : ℝ) (hc : c ≠ 0) (a : ℤ → ℝ) (ha : SpacedSequence a)
    (j : ℤ) (y : RealVector 1 × RealVector 1) :
    aux_liftPlaneKernel
      (tensorSquare (aux_mainAuxOne_windowSchwartz psi (a j) (ha j).1)) y =
      c⁻¹ * aux_whitneySequence (fun v => c * tensorSquare psi v) a j y := by sorry

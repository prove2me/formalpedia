-- Prove2me | Theorems.hex_14.hex_c8.Thm_Auto_aux_mainBumpOneLongOne_eLpNorm_sq_const_mul
-- name    : Auto.aux_mainBumpOneLongOne_eLpNorm_sq_const_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:27:50.038107+00:00
-- url     : https://prove2.me/theorems/14c8fa34-e3e7-54dc-834e-7a75c5c3e076
-- title:
--   Auto: aux main Bump One Long One e Lp Norm sq const mul
-- statement:
--   The Auto construction uses the aux main Bump One Long One e Lp Norm sq const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2198-L2209
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2198-L2209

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

theorem Auto.aux_mainBumpOneLongOne_eLpNorm_sq_const_mul {X : Type*} [MeasurableSpace X]
    (c : ℝ) (hc : 0 ≤ c) (g : X → ℝ) (mu : Measure X) :
    eLpNorm (fun x => c * g x) 2 mu ^ 2 =
      ENNReal.ofReal (c ^ 2) * eLpNorm g 2 mu ^ 2 := by sorry

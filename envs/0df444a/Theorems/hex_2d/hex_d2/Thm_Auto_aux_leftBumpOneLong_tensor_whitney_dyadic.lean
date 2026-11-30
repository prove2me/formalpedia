-- Prove2me | Theorems.hex_2d.hex_d2.Thm_Auto_aux_leftBumpOneLong_tensor_whitney_dyadic
-- name    : Auto.aux_leftBumpOneLong_tensor_whitney_dyadic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:12:02.379245+00:00
-- url     : https://prove2.me/theorems/2dd29bc2-2c20-5284-80ab-a2323e4ac115
-- title:
--   Auto: aux left Bump One Long tensor whitney dyadic
-- statement:
--   The Auto construction uses the aux left Bump One Long tensor whitney dyadic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9228-L9268
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9228-L9268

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

theorem Auto.aux_leftBumpOneLong_tensor_whitney_dyadic {n : ℕ} (hn : 2 ≤ n)
    (psi : SchwartzMap ℝ ℝ) (c : ℝ) (hc : 0 < c) (Psi : WhitneyKernelData)
    (hkernel : Psi.kernel = fun v => c * tensorSquare psi v)
    (f : ReductionNormalizedTuple n) :
    aux_dyadicVariationBound
      (4 * (c⁻¹ * C_inductPositiveTermsReductionWhitney n))
      (fun x => psi x) f.1 := by sorry

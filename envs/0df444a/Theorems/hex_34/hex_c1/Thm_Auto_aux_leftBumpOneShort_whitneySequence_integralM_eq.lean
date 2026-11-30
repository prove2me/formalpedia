-- Prove2me | Theorems.hex_34.hex_c1.Thm_Auto_aux_leftBumpOneShort_whitneySequence_integralM_eq
-- name    : Auto.aux_leftBumpOneShort_whitneySequence_integralM_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:10:08.710225+00:00
-- url     : https://prove2.me/theorems/34c185c1-e1a6-4066-8fae-b865586d7011
-- title:
--   Auto: aux left Bump One Short whitney Sequence integral M eq
-- statement:
--   The Auto construction uses the aux left Bump One Short whitney Sequence integral M eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6535-L6563
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6535-L6563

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

theorem Auto.aux_leftBumpOneShort_whitneySequence_integralM_eq
    (c : ℝ) (psi : SchwartzMap ℝ ℝ) (a : ℤ → ℝ) :
    aux_whitneySequence
      (fun v : RealPlane => c * integralFctKernel (fun x => psi x)
        (WithLp.toLp 2 ![v.1, v.2])) a =
      fun j y => c * aux_leftBumpOneShort_integralM (a j) psi y := by sorry

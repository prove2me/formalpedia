-- Prove2me | solution 1 for Auto.mainAuxTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:14:37.03348+00:00
-- url     : https://prove2.me/submissions/ae2c7906-4c20-4faa-aeb1-74817597ac7f

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_94.hex_b7.Thm_Auto_shortLongFtcReduction
public import Theorems.hex_ea.hex_cb.Thm_Auto_aux_mainBumpOne_C_mainAuxOne_pos
public import Theorems.hex_67.hex_67.Thm_Auto_aux_mainAuxTwo_dyadic
public import Theorems.hex_95.hex_a9.Thm_Auto_aux_mainAuxTwo_T_hyp

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (psi : SchwartzMap ℝ ℝ)
    (hpsi : aux_mainAuxiliaryTwoHypotheses psi)
    (f : ReductionNormalizedTuple n) :
    aux_variationBound (C_mainAuxTwo n) (fun x ↦ psi x) f.1 := by
  have hdyadic := aux_mainAuxTwo_dyadic hn psi hpsi f
  have hT := aux_mainAuxTwo_T_hyp psi hpsi
  rw [C_mainAuxTwo]
  convert shortLongFtcReduction hn psi hT f 1 (by norm_num)
    (4 * C_mainAuxOne n)
    (mul_pos (by norm_num) (aux_mainBumpOne_C_mainAuxOne_pos n)) hdyadic using 1;
    ring
end Auto

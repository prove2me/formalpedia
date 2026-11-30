-- Prove2me | solution 1 for Auto.aux_mainAuxOne_product_rescale_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:22:30.964462+00:00
-- url     : https://prove2.me/submissions/86d47104-719e-4576-b765-1ffee1ad6fbe

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_6b.hex_a5.Thm_Auto_aux_mainAuxOne_windowSchwartz_apply
public import Theorems.hex_d7.hex_5e.Thm_Auto_aux_mainAuxOne_scaledWindowSchwartz_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (psi : SchwartzMap ℝ ℝ)
    (t : ℝ) (ht : 0 < t) (a : ℤ → ℝ) (ha : SpacedSequence a)
    (j : ℤ) (y : RealVector 1 × RealVector 1) :
    aux_liftPlaneKernel
      (tensorSquare (aux_mainAuxOne_windowSchwartz psi (a j * t)
        (mul_pos (ha j).1 ht))) y =
      (2 : ℝ) ^ 4 *
        aux_whitneyProductSequence (aux_mainAuxOne_scaledWindowSchwartz psi t ht) a j y := by
  simp only [aux_liftPlaneKernel, tensorSquare, aux_whitneyProductSequence,
    aux_windowRescale, aux_mainAuxOne_windowSchwartz_apply,
    aux_mainAuxOne_scaledWindowSchwartz_apply]
  have hapos : a j ≠ 0 := ne_of_gt (ha j).1
  field_simp [hapos, ht.ne']
end Auto

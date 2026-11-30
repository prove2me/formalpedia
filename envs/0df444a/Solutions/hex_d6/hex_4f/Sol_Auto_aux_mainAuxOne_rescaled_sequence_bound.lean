-- Prove2me | solution 1 for Auto.aux_mainAuxOne_rescaled_sequence_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:08:53.185475+00:00
-- url     : https://prove2.me/submissions/82d25a8c-eaf7-4617-bb09-9f8a89c3becd

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_0c.hex_e5.Thm_Auto_aux_mainAuxOne_scaled_product_bound
public import Theorems.hex_c9.hex_8a.Thm_Auto_aux_mainAuxOne_product_rescale_identity
public import Theorems.hex_e3.hex_e2.Thm_Auto_aux_kernelSequenceSeminorm_const_mul


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (psi : SchwartzMap ℝ ℝ) (hpsi : aux_mainAuxiliaryHypotheses psi)
    (t : ℝ) (ht : t ∈ Set.Icc 1 2) (a : ℤ → ℝ) (ha : SpacedSequence a) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (fun j y => aux_liftPlaneKernel
        (tensorSquare (aux_mainAuxOne_windowSchwartz psi (a j * t)
          (mul_pos (ha j).1 (lt_of_lt_of_le zero_lt_one ht.1)))) y) ≤
      ENNReal.ofReal (C_mainAuxOne n) := by
  let eta := aux_mainAuxOne_scaledWindowSchwartz psi t
    (lt_of_lt_of_le zero_lt_one ht.1)
  have hscaled : kernelSequenceSeminorm n 1 (by omega) (by omega)
      (aux_whitneyProductSequence eta a) ≤
      ENNReal.ofReal (C_inductPositiveTermsReductionWhitneyProduct n) := by
    dsimp [eta]
    exact aux_mainAuxOne_scaled_product_bound hn psi hpsi t ht a ha
  have hseq :
      (fun j y => aux_liftPlaneKernel
        (tensorSquare (aux_mainAuxOne_windowSchwartz psi (a j * t)
          (mul_pos (ha j).1 (lt_of_lt_of_le zero_lt_one ht.1)))) y) =
      fun j y => (2 : ℝ) ^ 4 * aux_whitneyProductSequence eta a j y := by
    funext j y
    dsimp [eta]
    exact aux_mainAuxOne_product_rescale_identity psi t
      (lt_of_lt_of_le zero_lt_one ht.1) a ha j y
  rw [hseq, aux_kernelSequenceSeminorm_const_mul (by omega) (by omega)
    ((2 : ℝ) ^ 4) (by positivity)]
  calc
    ENNReal.ofReal ((2 : ℝ) ^ 4) *
        kernelSequenceSeminorm n 1 (by omega) (by omega)
          (aux_whitneyProductSequence eta a) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 4) *
          ENNReal.ofReal (C_inductPositiveTermsReductionWhitneyProduct n) :=
      mul_le_mul_of_nonneg_left hscaled bot_le
    _ = ENNReal.ofReal (C_mainAuxOne n) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      rfl
end Auto

-- Prove2me | solution 1 for Auto.aux_mainAuxOne_scaledWindowSchwartz_fourier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:23:32.900937+00:00
-- url     : https://prove2.me/submissions/9ebb1881-e659-43f8-ba4e-0c413a5700b1

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_7b.hex_06.Thm_Auto_aux_mainAuxOne_windowRescale_fourier
public import Theorems.hex_59.hex_45.Thm_Auto_aux_mainAuxOne_fourier_real_const_mul

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (psi : SchwartzMap ℝ ℝ)
    (t : ℝ) (ht : 0 < t) (xi : ℝ) :
    FourierTransform.fourier
        (fun x : ℝ => (aux_mainAuxOne_scaledWindowSchwartz psi t ht x : ℂ)) xi =
      ((2 : ℝ) ^ (-2 : ℤ) : ℂ) *
        FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) (t * xi) := by
  rw [show (fun x : ℝ => (aux_mainAuxOne_scaledWindowSchwartz psi t ht x : ℂ)) =
      fun x => (((2 : ℝ) ^ (-2 : ℤ) * aux_windowRescale psi t x : ℝ) : ℂ) by
        funext x
        norm_cast]
  rw [aux_mainAuxOne_fourier_real_const_mul,
    aux_mainAuxOne_windowRescale_fourier t ht psi xi]
  norm_cast
end Auto

-- Prove2me | solution 1 for Auto.aux_smoothingPartialSum_finite_algebra
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:11:59.371676+00:00
-- url     : https://prove2.me/submissions/e02f6e0a-2962-499f-81b9-b697386dd528

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_26.hex_ba.Thm_Auto_aux_smoothing_phiZero_partial_sum
public import Theorems.hex_51.hex_5a.Thm_Auto_aux_smoothing_G_convolution_sub_R
public import Theorems.hex_fc.hex_3c.Thm_Auto_aux_smoothing_Ico_convolution_sub_R
public import Theorems.hex_f5.hex_ef.Thm_Auto_aux_smoothing_G_RminusTwo_reproduces
public import Theorems.hex_27.hex_64.Thm_Auto_aux_smoothing_one_two_partial_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (N : ℕ) (hN : 1 ≤ N) :
    windowBasedBumpFunctions.smoothingPartialSum b N =
      fun x ↦ aux_realConvolution (aux_indicator (Set.Ico 0 1))
        (aux_smoothing_R b (-(N : ℤ))) x -
        aux_realConvolution (aux_smoothing_G b) (aux_smoothing_R b ((N : ℤ) + 1)) x := by
  unfold windowBasedBumpFunctions.smoothingPartialSum
  rw [aux_smoothing_phiZero_partial_sum b N,
    aux_smoothing_one_two_partial_sum b N hN,
    aux_smoothing_G_convolution_sub_R b (-2) ((N : ℤ) + 1),
    aux_smoothing_Ico_convolution_sub_R b (-(N : ℤ)) 0,
    aux_smoothing_G_RminusTwo_reproduces]
  have hR0 : aux_smoothing_R b 0 = fun y ↦ b.phi0 y := by
    funext x
    simp [aux_smoothing_R, aux_realRescaled]
  rw [hR0]
  funext x
  change b.phi0 x +
      ((aux_realConvolution (aux_indicator (Set.Ico 0 1)) (fun y ↦ b.phi0 y) x - b.phi0 x) -
        aux_realConvolution (aux_smoothing_G b)
          (aux_smoothing_R b ((N : ℤ) + 1)) x) +
      (aux_realConvolution (aux_indicator (Set.Ico 0 1))
        (aux_smoothing_R b (-(N : ℤ))) x -
        aux_realConvolution (aux_indicator (Set.Ico 0 1)) (fun y ↦ b.phi0 y) x) = _
  ring
end Auto

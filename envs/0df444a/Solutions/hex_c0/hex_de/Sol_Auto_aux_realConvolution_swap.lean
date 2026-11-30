-- Prove2me | solution 1 for Auto.aux_realConvolution_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:55.316308+00:00
-- url     : https://prove2.me/submissions/1efb7390-4f67-4477-a3b7-13613d91a3e1

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (f g : ℝ → ℝ) (x : ℝ) :
    aux_realConvolution f g x = ∫ p : ℝ, f (x - p) * g p := by
  unfold aux_realConvolution
  calc
    (∫ y : ℝ, f y * g (x - y)) =
        ∫ y : ℝ, (fun p : ℝ => f (x - p) * g p) (x - y) := by
          apply integral_congr_ae
          filter_upwards [] with y
          congr 2; ring
    _ = ∫ p : ℝ, f (x - p) * g p :=
      integral_sub_left_eq_self (fun p : ℝ => f (x - p) * g p) volume x
end Auto

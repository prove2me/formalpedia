-- Prove2me | solution 1 for Auto.aux_smoothing_Ico_convolution_sub_R
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:32:13.971684+00:00
-- url     : https://prove2.me/submissions/f78766c0-0956-455a-9650-29dad6eb2e7c

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_eb.hex_40.Thm_Auto_aux_smoothing_Ico_mul_R_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (k l : ℤ) :
    aux_realConvolution (aux_indicator (Set.Ico 0 1))
      (fun x ↦ aux_smoothing_R b k x - aux_smoothing_R b l x) =
      fun x ↦ aux_realConvolution (aux_indicator (Set.Ico 0 1)) (aux_smoothing_R b k) x -
        aux_realConvolution (aux_indicator (Set.Ico 0 1)) (aux_smoothing_R b l) x := by
  funext x
  unfold aux_realConvolution
  rw [show (fun y : ℝ => aux_indicator (Set.Ico 0 1) y *
      (aux_smoothing_R b k (x - y) - aux_smoothing_R b l (x - y))) =
      fun y ↦ aux_indicator (Set.Ico 0 1) y * aux_smoothing_R b k (x - y) -
        aux_indicator (Set.Ico 0 1) y * aux_smoothing_R b l (x - y) by
        funext y
        ring,
    integral_sub (aux_smoothing_Ico_mul_R_integrable b k x)
      (aux_smoothing_Ico_mul_R_integrable b l x)]
end Auto

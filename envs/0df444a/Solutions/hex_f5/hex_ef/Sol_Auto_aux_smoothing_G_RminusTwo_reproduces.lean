-- Prove2me | solution 1 for Auto.aux_smoothing_G_RminusTwo_reproduces
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:23:36.537292+00:00
-- url     : https://prove2.me/submissions/b450b7d0-8adc-414b-aea0-80a1e22ef2a6

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_32.hex_66.Thm_Auto_aux_smoothing_G_reproduces

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    aux_realConvolution (aux_smoothing_G b) (aux_smoothing_R b (-2)) = aux_smoothing_G b := by
  have hscale : aux_smoothing_R b (-2) =
      aux_realRescaled (1 / 4 : ℝ) (fun y ↦ b.phi0 y) := by
    funext x
    norm_num [aux_smoothing_R, aux_realRescaled]
  rw [hscale]
  change aux_realConvolution
      (fun x ↦ aux_realConvolution (aux_indicator (Set.Ico 0 1))
        (fun y ↦ b.phi0 y) x - b.phi0 x)
      (aux_realRescaled (1 / 4 : ℝ) (fun y ↦ b.phi0 y)) =
      fun x ↦ aux_realConvolution (aux_indicator (Set.Ico 0 1))
        (fun y ↦ b.phi0 y) x - b.phi0 x
  exact aux_smoothing_G_reproduces b
end Auto

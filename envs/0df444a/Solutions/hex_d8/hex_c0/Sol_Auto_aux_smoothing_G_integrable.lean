-- Prove2me | solution 1 for Auto.aux_smoothing_G_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:14:18.884809+00:00
-- url     : https://prove2.me/submissions/41e5eb03-3600-4341-97f2-95d5e00960ec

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
theorem _root_.solution (b : windowBasedBumpFunctions) :
    Integrable (aux_smoothing_G b) := by
  have hconv : Integrable (aux_realConvolution (aux_indicator (Set.Ico 0 1))
      (fun y ↦ b.phi0 y)) := by
    change Integrable ((aux_indicator (Set.Ico (0 : ℝ) 1) ⋆[
      ContinuousLinearMap.mul ℝ ℝ, volume] fun y ↦ b.phi0 y) : ℝ → ℝ)
    exact aux_smoothing_indicator_Ico_integrable.integrable_convolution
      (ContinuousLinearMap.mul ℝ ℝ) b.phi0.integrable
  exact hconv.sub b.phi0.integrable
end Auto

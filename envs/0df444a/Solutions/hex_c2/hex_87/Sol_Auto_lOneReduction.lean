-- Prove2me | solution 1 for Auto.lOneReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:04:30.350621+00:00
-- url     : https://prove2.me/submissions/41fed671-fab9-4117-aec5-fb524db5fdee

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_ac.hex_7c.Thm_Auto_aux_largeScaleSmoothing_tendsto_zero

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (M : RealPlane → ℝ) (hM : MemW0 M)
    (hcancel : ∀ ξ : ℝ, aux_fourierPlane M (ξ, -ξ) = 0) :
    Tendsto (fun t : ℝ => eLpNorm (aux_largeScaleSmoothing M t) 1 volume)
      atTop (nhds 0) := by
  exact aux_largeScaleSmoothing_tendsto_zero M hM hcancel
end Auto

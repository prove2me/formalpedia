-- Prove2me | solution 1 for Auto.aux_whitneyProduct_whitneyProductSequence_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:20:53.233875+00:00
-- url     : https://prove2.me/submissions/e6c2107a-ff55-49e3-bc5d-581bcca7096f

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (a : ℤ → ℝ) :
    aux_whitneyProductSequence (0 : SchwartzMap ℝ ℝ) a = 0 := by
  funext j y
  simp [aux_whitneyProductSequence, aux_liftPlaneKernel, aux_windowRescale,
    tensorSquare]
end Auto

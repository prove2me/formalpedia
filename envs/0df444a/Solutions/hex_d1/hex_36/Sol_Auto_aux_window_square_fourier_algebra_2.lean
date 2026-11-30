-- Prove2me | solution 2 for Auto.aux_window_square_fourier_algebra
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:08:55.77515+00:00
-- url     : https://prove2.me/submissions/7f03a16c-809b-4b85-a4f4-7b33c266d5ad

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
theorem _root_.solution (A B C : ℂ)
    (hAB : A * B = B) (hBC : C ^ 2 + (1 - B) ^ 2 = 1) :
    (A - B) ^ 2 = A ^ 2 - C ^ 2 := by
  calc
    (A - B) ^ 2 = A ^ 2 - 2 * (A * B) + B ^ 2 := by ring
    _ = A ^ 2 - 2 * B + B ^ 2 := by rw [hAB]
    _ = A ^ 2 + (1 - B) ^ 2 - 1 := by ring
    _ = A ^ 2 - C ^ 2 := by linear_combination hBC
end Auto

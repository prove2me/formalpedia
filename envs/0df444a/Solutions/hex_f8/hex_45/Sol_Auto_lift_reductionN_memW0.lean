-- Prove2me | solution 1 for Auto.lift_reductionN_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:57:32.012359+00:00
-- url     : https://prove2.me/submissions/ff54403e-ebe0-4329-bf3a-7978e50e968a

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_9b.hex_bd.Thm_Auto_liftPlaneKernel_memW0
public import Theorems.hex_bf.hex_79.Thm_Auto_nReduction


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (j : ℤ) :
    MemW0 (aux_liftPlaneKernel (reductionNKernel n D h j)) :=
  liftPlaneKernel_memW0 _ (nReduction hn D h j).1
end Auto

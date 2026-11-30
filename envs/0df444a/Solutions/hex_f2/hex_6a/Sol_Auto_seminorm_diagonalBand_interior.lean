-- Prove2me | solution 1 for Auto.seminorm_diagonalBand_interior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:57:50.479639+00:00
-- url     : https://prove2.me/submissions/4b4e0f42-de50-4f00-8065-59900e58a4c4

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_a4.hex_57.Thm_Auto_CnReduction_nonneg
public import Theorems.hex_a9.hex_84.Thm_Auto_CincreaseDataReduction_nonneg
public import Theorems.hex_63.hex_4b.Thm_Auto_seminorm_diagonalBand_interior_raw
public import Theorems.hex_9e.hex_d2.Thm_Auto_sqrt_decay_eighth

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 < n)
    (D : ReductionData) (h : ℕ) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (aux_diagonalBandSequence D h) ≤
      ENNReal.ofReal (Real.sqrt (C_nReduction * C_increaseDataReduction) *
        Real.rpow 2 (-(h : ℝ) / 8)) := by
  rw [← sqrt_decay_eighth CnReduction_nonneg CincreaseDataReduction_nonneg h]
  exact seminorm_diagonalBand_interior_raw hn D h
end Auto

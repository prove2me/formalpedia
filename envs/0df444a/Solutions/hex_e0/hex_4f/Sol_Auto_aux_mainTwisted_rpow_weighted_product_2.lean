-- Prove2me | solution 2 for Auto.aux_mainTwisted_rpow_weighted_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:56:31.538441+00:00
-- url     : https://prove2.me/submissions/f90cacfc-9a8e-46f9-8c5c-48bebd32b4e2

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Real
namespace Auto
theorem _root_.solution (C : ℝ) (q : ℕ) :
    ENNReal.ofReal (Real.rpow 2 ((q : ℝ) / 4)) *
      ENNReal.ofReal (C * Real.rpow 2 (-(((q + 1 : ℕ) : ℝ) / 2))) =
      ENNReal.ofReal (C * Real.rpow 2 (-(1 / 2 : ℝ) - ((q : ℝ) / 4))) := by
  rw [← ENNReal.ofReal_mul
    (p := Real.rpow 2 ((q : ℝ) / 4))
    (q := C * Real.rpow 2 (-(((q + 1 : ℕ) : ℝ) / 2)))
    (Real.rpow_nonneg (by norm_num) _)]
  congr 1
  calc
    Real.rpow 2 ((q : ℝ) / 4) *
        (C * Real.rpow 2 (-(((q + 1 : ℕ) : ℝ) / 2))) =
        C * (Real.rpow 2 ((q : ℝ) / 4) *
          Real.rpow 2 (-(((q + 1 : ℕ) : ℝ) / 2))) := by ring
    _ = C * Real.rpow 2 ((q : ℝ) / 4 - ((q + 1 : ℕ) : ℝ) / 2) := by
      change C * ((2 : ℝ) ^ ((q : ℝ) / 4) *
        (2 : ℝ) ^ (-(((q + 1 : ℕ) : ℝ) / 2))) =
          C * (2 : ℝ) ^ ((q : ℝ) / 4 - ((q + 1 : ℕ) : ℝ) / 2)
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2
    _ = C * Real.rpow 2 (-(1 / 2 : ℝ) - ((q : ℝ) / 4)) := by
      congr 2
      push_cast
      ring
end Auto

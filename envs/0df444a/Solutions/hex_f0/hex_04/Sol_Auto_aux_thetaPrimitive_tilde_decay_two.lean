-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_tilde_decay_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:14:02.411122+00:00
-- url     : https://prove2.me/submissions/6b00290a-7633-40e3-a6be-6bbefd75e6d4

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_e2.hex_6b.Thm_Auto_aux_thetaPrimitive_tilde_decay_two_sharp

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (u : ℝ) :
    |windowBasedBumpFunctions.thetaTilde b u| ≤
      C_thetaPrimitive 2 * bracketBump u ^ 2 := by
  calc
    |windowBasedBumpFunctions.thetaTilde b u| ≤
        (2 : ℝ) ^ 7 * C_uniPair * bracketBump u ^ 2 :=
      aux_thetaPrimitive_tilde_decay_two_sharp b u
    _ ≤ C_thetaPrimitive 2 * bracketBump u ^ 2 := by
      rw [C_thetaPrimitive]
      have hpow : 0 ≤ bracketBump u ^ 2 := by
        exact pow_nonneg (by rw [bracketBump]; positivity) _
      gcongr <;> norm_num [C_uniPair]
end Auto

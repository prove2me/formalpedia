-- Prove2me | solution 1 for Auto.aux_zpow_neg_nat_tendsto_zero_within
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:00:24.138647+00:00
-- url     : https://prove2.me/submissions/a4c23a8b-7aed-4b08-a214-51df39e96411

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
theorem _root_.solution :
    Tendsto (fun N : ℕ => (2 : ℝ) ^ (-(N : ℤ))) atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by
  have hpow : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have heq : (fun N : ℕ => (2 : ℝ) ^ (-(N : ℤ))) =
      fun N : ℕ => (1 / 2 : ℝ) ^ N := by
    funext N
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    norm_num
  have hzero : Tendsto (fun N : ℕ => (2 : ℝ) ^ (-(N : ℤ))) atTop (nhds 0) := by
    rw [heq]
    exact hpow
  refine tendsto_nhdsWithin_iff.2 ⟨hzero, ?_⟩
  filter_upwards [] with N
  change 0 < (2 : ℝ) ^ (-(N : ℤ))
  exact zpow_pos (by norm_num) _
end Auto

-- Prove2me | solution 1 for Auto.aux_phiThreeSmall.scaled_outside
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:50:42.910446+00:00
-- url     : https://prove2.me/submissions/f1a2899f-633b-4ccd-9c9d-44dbe3a70929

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
open Auto.aux_phiThreeSmall
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal
namespace Auto.aux_phiThreeSmall
theorem _root_.solution (k : ℤ) (hk : k < -2) (x : ℝ)
    (hx : 1 / 4 ≤ |x|) :
    (2 : ℝ) ^ (-k) * x ∉ Set.Icc (-1 : ℝ) 1 := by
  have hk' : 2 < -k := by omega
  have hscale : (4 : ℝ) < (2 : ℝ) ^ (-k) := by
    calc
      (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
      _ < (2 : ℝ) ^ (-k) := by
        exact zpow_lt_zpow_right₀ (by norm_num) hk'
  have hpos : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) _
  intro hmem
  have hupper : |(2 : ℝ) ^ (-k) * x| ≤ 1 := by
    exact abs_le.2 hmem
  rw [abs_mul, abs_of_pos hpos] at hupper
  nlinarith
end Auto.aux_phiThreeSmall

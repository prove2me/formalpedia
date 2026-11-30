-- Prove2me | solution 2 for Auto.aux_reduction_min_le_rpow_one_third
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:38:56.74756+00:00
-- url     : https://prove2.me/submissions/f6537251-7f9c-44d3-a52b-5f7fb026a75a

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {x : ℝ} (hx : 0 ≤ x) :
    min 1 x ≤ Real.rpow x (1 / 3 : ℝ) := by
  by_cases hxone : x ≤ 1
  · rw [min_eq_right hxone]
    have hiff := Real.le_rpow_inv_iff_of_pos hx hx (by norm_num : (0 : ℝ) < 3)
    norm_num at hiff
    apply hiff.mpr
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx hxone
    calc
      x ^ 3 = x * x ^ 2 := by ring
      _ ≤ x * 1 := mul_le_mul_of_nonneg_left hx2 hx
      _ = x := by ring
  · have hone : 1 ≤ x := le_of_not_ge hxone
    rw [min_eq_left hone]
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hone
      (by norm_num : (0 : ℝ) ≤ (1 / 3 : ℝ))
    simpa using h
end Auto

-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.log_moment_outer_kernel_comparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:50:26.66235+00:00
-- url     : https://prove2.me/submissions/9d85b00b-185d-4254-ad8c-a630ed90e76f

import Theorems.hex_d2.hex_a2.Thm_Kyprianou_Ch10_Grey_log_moment_inner_kernel_bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set

theorem solution (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 1 < z →
    let H := ∫ r in Ioc (0 : ℝ) (a*z), (Real.exp (-r) - 1 + r) / r^2 ∂volume
    H ≤ Real.log z + C ∧ Real.log z ≤ 2*H+C := by
  let C := 1 + |Real.log (a/2)| + |Real.log (2/a)|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro z hz
  have hz0 : 0 < z := zero_lt_one.trans hz
  obtain ⟨hN,hB,_,hLog⟩ := Kyprianou.Ch10.Grey.log_moment_inner_kernel_bounds (a*z)
    (mul_pos ha hz0).le
  by_cases h : 2 ≤ a*z
  · obtain ⟨hL,hU⟩ := hLog h
    have hEq : Real.log (a*z/2) = Real.log z + Real.log (a/2) := by
      rw [show a*z/2 = z*(a/2) by ring,Real.log_mul hz0.ne' (by positivity)]
    rw [hEq] at hL hU
    dsimp [C]
    constructor <;> linarith [le_abs_self (Real.log (a/2)),neg_abs_le (Real.log (a/2)),abs_nonneg (Real.log (2/a))]
  · have hSmall : a*z/2 ≤ 1 := by linarith [lt_of_not_ge h]
    have hz' : z ≤ 2/a := by
      apply (le_div_iff₀ ha).mpr
      linarith [lt_of_not_ge h, mul_comm a z]
    have hL := Real.log_le_log hz0 hz'
    have hlogz : 0 ≤ Real.log z := Real.log_nonneg hz.le
    dsimp [C]
    constructor <;> linarith [le_abs_self (Real.log (2/a)),abs_nonneg (Real.log (2/a)),abs_nonneg (Real.log (a/2))]

-- Prove2me | solution 1 for Noba2021.Bridges.uniformQuadraticJumpRemainder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:59:04.887357+00:00
-- url     : https://prove2.me/submissions/12a19aff-bd8f-478d-b588-0059b57c5f63

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_d6.hex_89.Thm_Noba2021_Bridges_localDensityIncrementBound
import Mathlib.Tactic
open MeasureTheory Set Noba2021
open scoped Interval
set_option autoImplicit false

theorem solution (f d e : ℝ → ℝ) (hf : Cline2 f d e) (x₀ : ℝ) (hx₀ : 0 < x₀) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 ≤ C ∧
      ∀ x z, |x-x₀| < r → |z| < r → |jumpIntegrand f d x z| ≤ C * z ^ 2 := by
  obtain ⟨ε,C,hε,hC,hLip⟩ :=
    Noba2021.Bridges.localDensityIncrementBound d e hf.2.2.2 x₀ hx₀
  let r := min 1 (min (x₀/3) (ε/3))
  have hr : 0 < r := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hrx : r ≤ x₀/3 := (min_le_right _ _).trans (min_le_left _ _)
  have hrε : r ≤ ε/3 := (min_le_right _ _).trans (min_le_right _ _)
  have hr1 : r ≤ 1 := min_le_left _ _
  refine ⟨r,C,hr,hr1,hC,?_⟩
  intro x z hx₁ hz
  have hx2 := abs_lt.mp hx₁
  have hx : 0 < x := by linarith [hx2.1]
  let y := x + z
  have hn := (abs_lt.mp hz).1
  have hp := (abs_lt.mp hz).2
  have hy : 0 < y := by dsimp [y]; linarith
  have hx' : x ∈ Ioi (0 : ℝ) := hx
  have hy' : y ∈ Ioi (0 : ℝ) := hy
  have hdf := hf.1.2.1
  have hfy : IntervalIntegrable d volume x y ∧
      f y-f x = ∫ u in x..y, d u := by
    rcases le_total x y with h | h
    · exact hdf.2.2 x hx' y hy' h
    · obtain ⟨hi,he⟩ := hdf.2.2 y hy' x hx' h
      refine ⟨hi.symm,?_⟩
      rw [intervalIntegral.integral_symm y x,← he]
      ring
  have hrem : f y-f x - d x*z = ∫ u in x..y, (d u-d x) := by
    rw [intervalIntegral.integral_sub hfy.1 intervalIntegrable_const, ← hfy.2]
    simp [y,mul_comm]
  rw [jumpIntegrand,if_pos (hz.trans_le hr1)]
  change |f y - f x - d x*z| ≤ C * z ^ 2
  rw [hrem,← Real.norm_eq_abs]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := x) (b := y) (f := fun u : ℝ => d u-d x) (C := C * |z|) (by
    intro t ht
    have hs : min x y ≤ t ∧ t ≤ max x y := ⟨ht.1.le,ht.2⟩
    have hzx : |t-x| ≤ |z| := by
      rcases le_total x y with h | h
      · rw [min_eq_left h,max_eq_right h] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
        exact (sub_le_sub_right hs.2 x).trans (by simpa [y] using le_abs_self z)
      · rw [min_eq_right h,max_eq_left h] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
        have hh : -(t-x) ≤ -z := by dsimp [y] at hs; linarith
        exact hh.trans (neg_le_abs z)
    have hxt : x ∈ Ioo (x₀-ε) (x₀+ε) := ⟨by linarith [hx2.1],by linarith [hx2.2]⟩
    have ht' : t ∈ Ioo (x₀-ε) (x₀+ε) := by
      have hh := abs_lt.mp (hzx.trans_lt hz)
      exact ⟨by linarith [hh.1,hx2.1],by linarith [hh.2,hx2.2]⟩
    rw [Real.norm_eq_abs]
    exact (hLip x t hxt ht').trans (mul_le_mul_of_nonneg_left hzx hC))
  simpa only [y,add_sub_cancel_left, mul_assoc, abs_mul_abs_self, pow_two] using hbound

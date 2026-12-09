-- Prove2me | solution 1 for Noba2021.Bridges.localDensityIncrementBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:19:42.643131+00:00
-- url     : https://prove2.me/submissions/f15f4c6d-da0a-4cca-8386-f45a3c5962d9

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib.Tactic
open MeasureTheory Set Noba2021
open scoped Interval
set_option autoImplicit false

theorem solution (f d : ℝ → ℝ) (h : DensityOn f d (Ioi 0)) (x : ℝ) (hx : 0 < x) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ u v : ℝ, u ∈ Ioo (x-r) (x+r) → v ∈ Ioo (x-r) (x+r) →
        |f v-f u| ≤ C * |v-u| := by
  obtain ⟨e,C,he,hC⟩ := h.2.1 x hx
  let r := min x e
  have hr : 0 < r := lt_min hx he
  refine ⟨r,max 0 C,hr,le_max_left _ _,?_⟩
  have hb (s : ℝ) (hs : s ∈ Ioo (x-r) (x+r)) :
      s ∈ Ioi 0 ∧ s ∈ Ioo (x-e) (x+e) := by
    have hxr : r ≤ x := min_le_left _ _
    have her : r ≤ e := min_le_right _ _
    have hs₁ : x-r < s := hs.1
    have hs₂ : s < x+r := hs.2
    exact ⟨show 0 < s by linarith, show x-e < s ∧ s < x+e by constructor <;> linarith⟩
  have hordered (u v : ℝ) (hu : u ∈ Ioo (x-r) (x+r))
      (hv : v ∈ Ioo (x-r) (x+r)) (huv : u ≤ v) :
      |f v-f u| ≤ max 0 C * |v-u| := by
    rw [(h.2.2 u (hb u hu).1 v (hb v hv).1 huv).2, ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro w hw
    rw [uIoc_of_le huv] at hw
    have hw' : w ∈ Ioo (x-r) (x+r) :=
      ⟨hu.1.trans hw.1,hv.2.trans_le' hw.2⟩
    rw [Real.norm_eq_abs]
    exact (hC w (hb w hw')).trans (le_max_right _ _)
  intro u v hu hv
  rcases le_total u v with h | h
  · exact hordered u v hu hv h
  · simpa only [abs_sub_comm (f u) (f v), abs_sub_comm u v] using hordered v u hv hu h

-- Prove2me | solution 1 for RoughSurfaceScattering.Gimp_offdiag_decay
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T10:48:02.395317+00:00
-- url     : https://prove2.me/submissions/87633a06-661d-4d2c-bb07-11efc7a64163
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_c6.hex_dc.Thm_RoughSurfaceScattering_Gimp_offdiag_near_bound
import Theorems.hex_d3.hex_ce.Thm_RoughSurfaceScattering_Gimp_offdiag_far_decay

open MeasureTheory
open RoughSurfaceScattering

lemma six_mono {a1 a2 a3 a4 a5 a6 b b' : ℝ} (h : a1 ≤ b ∧ a2 ≤ b ∧ a3 ≤ b ∧ a4 ≤ b ∧ a5 ≤ b ∧ a6 ≤ b)
    (hb : b ≤ b') : a1 ≤ b' ∧ a2 ≤ b' ∧ a3 ≤ b' ∧ a4 ≤ b' ∧ a5 ≤ b' ∧ a6 ≤ b' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1.trans hb, h2.trans hb, h3.trans hb, h4.trans hb, h5.trans hb, h6.trans hb⟩

theorem solution (k : ℝ) (hk : 0 < k) (a B ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x y : R2, a < x 1 → x 1 ≤ B → a < y 1 → y 1 ≤ B → ε ≤ ‖x - y‖ →
      ∀ v : R2, ‖v‖ ≤ 1 →
      ‖Gimp k a 1 x y‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x' => Gimp k a 1 x' y) x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x'' => fderiv ℝ (fun x' => Gimp k a 1 x' y) x'') x‖ ≤
        C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun y' => Gimp k a 1 x y') y v‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y v) x‖ ≤
        C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x'' => fderiv ℝ (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y v) x'')
          x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨R, C1, hfar⟩ := Gimp_offdiag_far_decay k hk a B
  obtain ⟨C2, hnear⟩ := Gimp_offdiag_near_bound k hk a B ε R hε
  refine ⟨max C1 (max C2 0 * (1 + |R|) ^ (3 / 2 : ℝ)), fun x y hx hxB hy hyB hxy v hv => ?_⟩
  set d := |x 0 - y 0| with hd
  have hd0 : 0 ≤ d := abs_nonneg _
  have hw : 0 < (1 + d) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  rcases le_or_gt R d with hR | hR
  · refine six_mono (hfar x y hx hxB hy hyB hR v hv) ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hw.le
  · refine six_mono (hnear x y hx hxB hy hyB hxy hR.le v hv) ?_
    have hR0 : d ≤ |R| := hR.le.trans (le_abs_self R)
    have h1 : 1 ≤ (1 + |R|) ^ (3 / 2 : ℝ) * (1 + d) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _), one_mul]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have hm0 : 0 ≤ max C2 0 := le_max_right _ _
    calc C2 ≤ max C2 0 := le_max_left _ _
      _ ≤ max C2 0 * ((1 + |R|) ^ (3 / 2 : ℝ) * (1 + d) ^ (-(3 / 2 : ℝ))) := le_mul_of_one_le_right hm0 h1
      _ = max C2 0 * (1 + |R|) ^ (3 / 2 : ℝ) * (1 + d) ^ (-(3 / 2 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le

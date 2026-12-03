-- Prove2me | solution 1 for OrgDiversity.Optimal.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:16:07.652939+00:00
-- url     : https://prove2.me/submissions/2fd3f5ba-ffdc-41ad-a009-9f31e843d2ee

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_60.hex_7f.Def_OrgDiversity_Optimal_Model

open MeasureTheory
open OrgDiversity.Optimal

set_option autoImplicit false
set_option maxHeartbeats 800000

theorem solution (P : Params) (hP : P.Standing) (hA1 : P.Assumption1)
    (hA2 : P.Assumption2) (αhom : ℝ) (hhom : P.IsAlphaHom αhom)
    (α : ℝ) (hα : αhom < α) (hα1 : α ≤ 1) (k : ℝ) (hk : 0 < k) :
    0 < min (k * mbRhom P α) 1 := by
  rcases hP with ⟨hbL, hbLH, hBL, hBLH, hF0, hFstrict, hFcont, hFderiv, hFdensity, hFbound⟩
  rcases hhom with ⟨⟨hahalf, haone⟩, heq⟩
  have hbH : 0 < P.bH := lt_trans hbL hbLH
  have hah : 0 < αhom := by linarith only [hahalf]
  have ha : 0 < α := lt_trans hah hα
  have hone : 0 < 1 - αhom := by linarith only [haone]
  have hFpos (t : ℝ) (ht : 0 < t) : 0 < P.F t := by
    have h := hFstrict (show 0 ∈ Set.Ici (0 : ℝ) by simp) ht.le ht
    simpa only [hF0] using h
  have hthreshold : P.bH ≤ αhom * (P.bH + P.bL) := by
    by_contra hnot
    have hsmall : αhom * P.bL < (1 - αhom) * P.bH := by
      have hnot' := lt_of_not_ge hnot
      nlinarith only [hnot']
    have hratio : P.bH ≤ (P.BH / P.BL) * P.bL :=
      (div_le_iff₀ hbL).mp hA2
    have hscaled := mul_le_mul_of_nonneg_left hratio hone.le
    have hcoef : αhom < (1 - αhom) * (P.BH / P.BL) := by
      nlinarith only [hsmall, hscaled, hbL]
    have hFlt : P.F (αhom * P.bL) < P.F ((1 - αhom) * P.bH) :=
      hFstrict (mul_pos hah hbL).le (mul_pos hone hbH).le hsmall
    have hFright := hFpos ((1 - αhom) * P.bH) (mul_pos hone hbH)
    have hfirst := mul_lt_mul_of_pos_left hFlt hah
    have hsecond := mul_lt_mul_of_pos_right hcoef hFright
    nlinarith only [heq, hfirst, hsecond]
  have hsum : P.bH < α * (P.bH + P.bL) := by
    have := mul_lt_mul_of_pos_right hα (add_pos hbH hbL)
    linarith only [hthreshold, this]
  have hint (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      IntervalIntegrable P.F volume u v := by
    apply ContinuousOn.intervalIntegrable
    apply hFcont.mono
    intro t ht
    exact le_trans (le_min hu hv) ht.1
  have hx : 0 < P.bH / 2 := by positivity
  have hsupp (y : ℝ) (hy : 0 ≤ y) :
      P.F (P.bH / 2) * (y - P.bH / 2) ≤ Kint P y - Kint P (P.bH / 2) := by
    by_cases hxy : P.bH / 2 ≤ y
    · have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint 0 (P.bH / 2) le_rfl hx.le) (hint (P.bH / 2) y hx.le hy)
      have hi := intervalIntegral.integral_mono_on hxy intervalIntegrable_const
        (hint (P.bH / 2) y hx.le hy) (fun t ht =>
          hFstrict.monotoneOn hx.le (le_trans hx.le ht.1) ht.1)
      rw [intervalIntegral.integral_const] at hi
      simp only [smul_eq_mul] at hi
      dsimp only [Kint]
      nlinarith only [hadd, hi]
    · have hyx : y ≤ P.bH / 2 := le_of_not_ge hxy
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint 0 y le_rfl hy) (hint y (P.bH / 2) hy hx.le)
      have hi := intervalIntegral.integral_mono_on hyx (hint y (P.bH / 2) hy hx.le)
        intervalIntegrable_const (fun t ht =>
          hFstrict.monotoneOn (le_trans hy ht.1) hx.le ht.2)
      rw [intervalIntegral.integral_const] at hi
      simp only [smul_eq_mul] at hi
      dsimp only [Kint]
      nlinarith only [hadd, hi]
  have hsH := hsupp (α * P.bH) (mul_pos ha hbH).le
  have hsL := hsupp (α * P.bL) (mul_pos ha hbL).le
  have hgain : 0 < P.F (P.bH / 2) * (α * (P.bH + P.bL) - P.bH) :=
    mul_pos (hFpos (P.bH / 2) hx) (sub_pos.mpr hsum)
  have hmb : 0 < mbRhom P α := by
    dsimp only [mbRhom]
    nlinarith only [hsH, hsL, hgain]
  exact lt_min (mul_pos hk hmb) zero_lt_one

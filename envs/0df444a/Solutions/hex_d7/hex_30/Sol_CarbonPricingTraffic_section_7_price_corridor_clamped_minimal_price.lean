-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_clamped_minimal_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:09:57.274621+00:00
-- url     : https://prove2.me/submissions/18320ec8-8188-4e98-be6b-4ce35e8afbcb

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_dd.Thm_CarbonPricingTraffic_section_7_robust_price_implementation_error

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B : ℝ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) :
    let lc := min hi (max lo m)
    lo ≤ lc ∧ lc ≤ hi ∧ xs lc ∈ N.WE1 τ g lc ∧
      (lo < lc → ∀ y ∈ N.WE1 τ g lc, B ≤ N.G1 g y) ∧
      (lc < hi → ∀ y ∈ N.WE1 τ g lc, N.G1 g y ≤ B) := by
  intro lc
  set K := ∑ ip, g ip ^ 2 with hKdef
  have hK : 0 ≤ K := Finset.sum_nonneg fun ip _ => sq_nonneg _
  set Gf : ℝ → ℝ := fun t => N.G1 g (xs t) with hGf
  have lip : ∀ s t, 0 ≤ s → 0 ≤ t → μ * |Gf t - Gf s| ≤ |t - s| * K := fun s t hs ht =>
    (section_7_robust_price_implementation_error N τ μ hμ hsm g s t (xs s) (xs t)
      (hxs s hs) (hxs t ht)).1
  have anti : ∀ s t, 0 ≤ s → s ≤ t → Gf t ≤ Gf s := fun s t hs hst =>
    (section_7_robust_price_implementation_error N τ μ hμ hsm g s t (xs s) (xs t)
      (hxs s hs) (hxs t (hs.trans hst))).2.1 hst
  have uniq : ∀ t, 0 ≤ t → ∀ y ∈ N.WE1 τ g t, N.G1 g y = Gf t := by
    intro t ht y hy
    have h := (section_7_robust_price_implementation_error N τ μ hμ hsm g t t (xs t) y
      (hxs t ht) hy).1
    rw [sub_self, abs_zero, zero_mul] at h
    have : |N.G1 g y - Gf t| ≤ 0 := by
      by_contra hc; push Not at hc; nlinarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  obtain ⟨⟨hm0, hmB⟩, hmleast⟩ := hm
  have hGm : Gf m ≤ B := hmB _ (hxs m hm0)
  have below : ∀ t, 0 ≤ t → t < m → B < Gf t := by
    intro t ht htm
    by_contra hc; push Not at hc
    have : m ≤ t := hmleast ⟨ht, fun y hy => (uniq t ht y hy).trans_le hc⟩
    linarith
  have atm : 0 < m → Gf m = B := by
    intro hmpos
    by_contra hne
    have hlt : Gf m < B := lt_of_le_of_ne hGm hne
    set r := μ * (B - Gf m) / (K + 1)
    have hr : 0 < r := by
      apply div_pos (mul_pos hμ (by linarith)) (by linarith)
    set t := max 0 (m - r)
    have ht0 : 0 ≤ t := le_max_left _ _
    have htm : t < m := max_lt hmpos (by linarith)
    have hmt : m - t ≤ r := by
      have : m - r ≤ t := le_max_right _ _
      linarith
    have h1 := below t ht0 htm
    have h2 := lip t m ht0 hm0
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ m - t)] at h2
    have h3 : μ * (Gf t - Gf m) ≤ (m - t) * K := by
      have := neg_abs_le (Gf m - Gf t)
      nlinarith [abs_nonneg (Gf m - Gf t)]
    have h4 : (m - t) * K ≤ r * K := mul_le_mul_of_nonneg_right hmt hK
    have h5 : r * K < μ * (B - Gf m) := by
      have hpos : 0 < μ * (B - Gf m) := mul_pos hμ (by linarith)
      have : r * (K + 1) = μ * (B - Gf m) := by
        simp only [r]; field_simp
      nlinarith
    have : μ * (Gf t - Gf m) < μ * (B - Gf m) := by linarith
    have : Gf t < B := by
      have := lt_of_mul_lt_mul_left this hμ.le
      linarith
    linarith
  have hlc0 : 0 ≤ lc := hlo.trans (le_min hlohi (le_max_left _ _))
  refine ⟨le_min hlohi (le_max_left _ _), min_le_left _ _, hxs lc hlc0, fun hlt y hy => ?_,
    fun hlt y hy => ?_⟩
  · rw [uniq lc hlc0 y hy]
    have hmlo : lo < m := by
      by_contra hc; push Not at hc
      have : lc ≤ lo := (min_le_right _ _).trans (max_le le_rfl hc)
      linarith
    have hlcm : lc ≤ m := (min_le_right _ _).trans (max_le hmlo.le le_rfl)
    rcases lt_or_eq_of_le hlcm with h | h
    · exact (below lc hlc0 h).le
    · rw [h, atm (lt_of_le_of_lt hlo hmlo)]
  · rw [uniq lc hlc0 y hy]
    have hlceq : lc = max lo m := by
      rcases le_total hi (max lo m) with h | h
      · exfalso; have : lc = hi := min_eq_left h; linarith
      · exact min_eq_right h
    have hmlc : m ≤ lc := by rw [hlceq]; exact le_max_right _ _
    exact (anti m lc hm0 hmlc).trans hGm

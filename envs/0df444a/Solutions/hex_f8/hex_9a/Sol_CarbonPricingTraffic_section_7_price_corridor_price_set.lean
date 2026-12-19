-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_price_set
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:38:25.144172+00:00
-- url     : https://prove2.me/submissions/fed3a1a6-97c7-4b34-b3e2-f6730bccc4e0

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
    (Mx : ℝ)
    (hMx : IsLUB ({t : ℝ | 0 ≤ t ∧ ∃ y ∈ N.WE1 τ g t, B ≤ N.G1 g y} ∪ {0}) Mx)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (t : ℝ) (ht : lo ≤ t ∧ t ≤ hi) :
    ((lo < t → B ≤ N.G1 g (xs t)) ∧ (t < hi → N.G1 g (xs t) ≤ B)) ↔
      (min hi (max lo m) ≤ t ∧ t ≤ min hi (max lo Mx)) := by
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
  -- one-sided Lipschitz forms
  have lipU : ∀ s t, 0 ≤ s → s ≤ t → μ * (Gf s - Gf t) ≤ (t - s) * K := by
    intro s t hs hst
    have h := lip s t hs (hs.trans hst)
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ t - s)] at h
    have := le_abs_self (Gf s - Gf t)
    rw [abs_sub_comm] at this
    nlinarith [mul_le_mul_of_nonneg_left this hμ.le]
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
  obtain ⟨hub, hleast⟩ := hMx
  have hMx0 : 0 ≤ Mx := hub (Or.inr rfl)
  have above : ∀ t, Mx < t → Gf t < B := by
    intro t ht
    by_contra hc; push Not at hc
    have : t ≤ Mx := hub (Or.inl ⟨by linarith, xs t, hxs t (by linarith), hc⟩)
    linarith
  have hGle : Gf Mx ≤ B := by
    by_contra hc; push Not at hc
    set r := μ * (Gf Mx - B) / (K + 1)
    have hr : 0 < r := div_pos (mul_pos hμ (by linarith)) (by linarith)
    have h1 := above (Mx + r) (by linarith)
    have h2 := lipU Mx (Mx + r) hMx0 (by linarith)
    have h5 : r * K < μ * (Gf Mx - B) := by
      have : r * (K + 1) = μ * (Gf Mx - B) := by simp only [r]; field_simp
      nlinarith [mul_pos hμ (by linarith : (0:ℝ) < Gf Mx - B)]
    have : μ * (Gf Mx - Gf (Mx + r)) < μ * (Gf Mx - B) := by
      have : Mx + r - Mx = r := by ring
      rw [this] at h2; linarith
    have := lt_of_mul_lt_mul_left this hμ.le
    linarith
  have hGge : 0 < Mx → B ≤ Gf Mx := by
    intro hpos
    by_contra hc; push Not at hc
    set r := min (μ * (B - Gf Mx) / (K + 1)) Mx
    have hr0 : 0 < μ * (B - Gf Mx) / (K + 1) := div_pos (mul_pos hμ (by linarith)) (by linarith)
    have hr : 0 < r := lt_min hr0 hpos
    -- some element of the set exceeds Mx - r
    obtain ⟨s, hs, hsr⟩ : ∃ s ∈ ({t : ℝ | 0 ≤ t ∧ ∃ y ∈ N.WE1 τ g t, B ≤ N.G1 g y} ∪ {0}),
        Mx - r < s := by
      by_contra hne; push Not at hne
      have := hleast (fun s hs => hne s hs)
      linarith
    have hrM : r ≤ Mx := min_le_right _ _
    have hs0 : 0 < s := by linarith
    rcases hs with ⟨_, y, hy, hyB⟩ | hs
    · have hsM : s ≤ Mx := hub (Or.inl ⟨hs0.le, y, hy, hyB⟩)
      rw [uniq s hs0.le y hy] at hyB
      have h2 := lipU s Mx hs0.le hsM
      have h3 : (Mx - s) * K ≤ r * K := mul_le_mul_of_nonneg_right (by linarith) hK
      have h4 : r * K ≤ μ * (B - Gf Mx) / (K + 1) * K :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hK
      have h5 : μ * (B - Gf Mx) / (K + 1) * K < μ * (B - Gf Mx) := by
        have hp : 0 < μ * (B - Gf Mx) := mul_pos hμ (by linarith)
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      have : μ * (Gf s - Gf Mx) < μ * (B - Gf Mx) := by linarith
      have := lt_of_mul_lt_mul_left this hμ.le
      linarith
    · simp at hs; linarith
  have hMx' : IsLUB ({t : ℝ | 0 ≤ t ∧ ∃ y ∈ N.WE1 τ g t, B ≤ N.G1 g y} ∪ {0}) Mx :=
    ⟨hub, hleast⟩
  have hmMx : m ≤ Mx := by
    rcases lt_or_eq_of_le hm0 with hpos | hz
    · exact hub (Or.inl ⟨hm0, xs m, hxs m hm0, (atm hpos).ge⟩)
    · rw [← hz]; exact hMx0
  -- below the threshold emissions are at least the budget
  have belowM : ∀ t, 0 ≤ t → t < Mx → B ≤ Gf t := by
    intro t ht htM
    obtain ⟨s, hs, hts⟩ : ∃ s ∈ ({t : ℝ | 0 ≤ t ∧ ∃ y ∈ N.WE1 τ g t, B ≤ N.G1 g y} ∪ {0}),
        t < s := by
      by_contra hne; push Not at hne
      have := hleast (fun s hs => hne s hs)
      linarith
    rcases hs with ⟨hs0, y, hy, hyB⟩ | hs
    · rw [uniq s hs0 y hy] at hyB
      exact hyB.trans (anti t s ht hts.le)
    · simp at hs; linarith
  have ht0 : 0 ≤ t := hlo.trans ht.1
  constructor
  · rintro ⟨hupt, hdownt⟩
    constructor
    · by_contra hc; push Not at hc
      have hthi : t < hi := lt_of_lt_of_le hc (min_le_left _ _)
      have hG := hdownt hthi
      have hlt : t < max lo m := lt_of_lt_of_le hc (min_le_right _ _)
      have htm : t < m := by
        rcases le_total lo m with h | h
        · rwa [max_eq_right h] at hlt
        · rw [max_eq_left h] at hlt; linarith [ht.1]
      have := below t ht0 htm
      change N.G1 g (xs t) ≤ B at hG
      change B < N.G1 g (xs t) at this
      linarith
    · by_contra hc; push Not at hc
      have hlMhi : min hi (max lo Mx) < hi := lt_of_lt_of_le hc ht.2
      have hlMeq : min hi (max lo Mx) = max lo Mx := by
        rcases le_total hi (max lo Mx) with h | h
        · rw [min_eq_left h] at hlMhi; exact absurd hlMhi (lt_irrefl _)
        · exact min_eq_right h
      rw [hlMeq] at hc
      have hlot : lo < t := lt_of_le_of_lt (le_max_left _ _) hc
      have hMt : Mx < t := lt_of_le_of_lt (le_max_right _ _) hc
      have h1 := hupt hlot
      have h2 := above t hMt
      change B ≤ N.G1 g (xs t) at h1
      change N.G1 g (xs t) < B at h2
      linarith
  · rintro ⟨hlm, hlM⟩
    constructor
    · intro hlot
      have hle : t ≤ max lo Mx := hlM.trans (min_le_right _ _)
      have htM : t ≤ Mx := by
        rcases le_total lo Mx with h | h
        · rwa [max_eq_right h] at hle
        · rw [max_eq_left h] at hle; linarith
      rcases lt_or_eq_of_le htM with h | h
      · exact belowM t ht0 h
      · have : B ≤ Gf Mx := hGge (by linarith)
        rw [h]; exact this
    · intro hthi
      have hlmeq : min hi (max lo m) = max lo m := by
        rcases le_total hi (max lo m) with h | h
        · rw [min_eq_left h] at hlm; linarith
        · exact min_eq_right h
      rw [hlmeq] at hlm
      have hmt : m ≤ t := (le_max_right _ _).trans hlm
      exact (anti m t hm0 hmt).trans hGm

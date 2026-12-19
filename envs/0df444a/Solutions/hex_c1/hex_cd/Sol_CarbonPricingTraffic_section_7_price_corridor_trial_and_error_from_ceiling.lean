-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_trial_and_error_from_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:33:43.166978+00:00
-- url     : https://prove2.me/submissions/4224cfbf-e4ed-4149-a1e9-c5775ddff202

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_dd.Thm_CarbonPricingTraffic_section_7_robust_price_implementation_error

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B α : ℝ) (hα : 0 < α) (hαK : α * ∑ ip, g ip ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (Mx : ℝ)
    (hMx : IsLUB ({t : ℝ | 0 ≤ t ∧ ∃ y ∈ N.WE1 τ g t, B ≤ N.G1 g y} ∪ {0}) Mx)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hlohi : lo ≤ hi)
    (lam : ℕ → ℝ) (h0 : lam 0 = hi)
    (hstep : ∀ k, lam (k + 1) = min hi (max lo (lam k + α * (N.G1 g (xs (lam k)) - B)))) :
    Antitone lam ∧ (∀ k, min hi (max lo Mx) ≤ lam k ∧ lam k ≤ hi) ∧
      Filter.Tendsto lam Filter.atTop (nhds (min hi (max lo Mx))) := by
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
  -- one unclamped step from a price ≥ Mx stays ≥ Mx (when Mx > 0)
  have hstepM : 0 < Mx → ∀ t, Mx ≤ t → Mx ≤ t + α * (Gf t - B) := by
    intro hpos t ht
    have hGM := hGge hpos
    have h2 := lipU Mx t hMx0 ht
    have e1 : μ * (α * (Gf t - B)) ≥ α * (μ * (Gf t - Gf Mx)) := by
      have : 0 ≤ α * μ * (Gf Mx - B) := mul_nonneg (mul_nonneg hα.le hμ.le) (by linarith)
      nlinarith
    have e2 : α * (μ * (Gf t - Gf Mx)) ≥ -(α * ((t - Mx) * K)) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hα.le]
    have e3 : α * ((t - Mx) * K) ≤ μ * (t - Mx) := by
      calc α * ((t - Mx) * K) = (t - Mx) * (α * K) := by ring
        _ ≤ (t - Mx) * μ := mul_le_mul_of_nonneg_left hαK (by linarith)
        _ = μ * (t - Mx) := by ring
    have : -(t - Mx) ≤ α * (Gf t - B) := by
      by_contra hc; push Not at hc
      have := mul_lt_mul_of_pos_left hc hμ
      linarith
    linarith
  set lc := min hi (max lo Mx) with hlc
  rcases le_or_gt hi Mx with hhiM | hhiM
  · -- the ceiling is below the threshold: the price stays at the ceiling
    have hlceq : lc = hi := min_eq_left (hhiM.trans (le_max_right _ _))
    have hconst : ∀ k, lam k = hi := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih =>
        rw [hstep k, ih]
        rcases lt_or_eq_of_le hMx0 with hpos | hz
        · have hG : B ≤ Gf hi := by
            rcases lt_or_eq_of_le hhiM with h | h
            · exact belowM hi (hlo.trans hlohi) h
            · rw [h]; exact hGge hpos
          have : hi ≤ hi + α * (N.G1 g (xs hi) - B) := by
            have := mul_nonneg hα.le (by linarith : 0 ≤ Gf hi - B)
            change hi ≤ hi + α * (Gf hi - B); linarith
          exact min_eq_left (this.trans (le_max_right _ _))
        · have hhi0 : hi = 0 := le_antisymm (hz ▸ hhiM) (hlo.trans hlohi)
          have hlo0 : lo = 0 := le_antisymm (hhi0 ▸ hlohi) hlo
          rw [hlo0, hhi0]
          exact min_eq_left (le_max_left _ _)
    have : lam = fun _ => hi := funext hconst
    rw [hlceq, this]
    exact ⟨fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, le_rfl⟩, tendsto_const_nhds⟩
  have hlceq : lc = max lo Mx := min_eq_right (max_le hlohi hhiM.le)
  have hlchi : lc ≤ hi := min_le_left _ _
  have hMlc : Mx ≤ lc := hlceq ▸ le_max_right _ _
  have hlolc : lo ≤ lc := hlceq ▸ le_max_left _ _
  have inv : ∀ k, lc ≤ lam k ∧ lam k ≤ hi := by
    intro k
    induction k with
    | zero => rw [h0]; exact ⟨hlchi, le_rfl⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [hstep k]
      refine ⟨le_min hlchi ?_, min_le_left _ _⟩
      rw [hlceq]
      rcases lt_or_eq_of_le hMx0 with hpos | hz
      · exact max_le_max le_rfl (hstepM hpos _ (hMlc.trans h1))
      · rw [← hz, max_eq_left hlo]; exact le_max_left _ _
  have hGk : ∀ k, Gf (lam k) ≤ B := fun k =>
    (anti Mx (lam k) hMx0 (hMlc.trans (inv k).1)).trans hGle
  have hmono : Antitone lam := by
    apply antitone_nat_of_succ_le
    intro k
    rw [hstep k]
    refine (min_le_right _ _).trans (max_le (hlolc.trans (inv k).1) ?_)
    have := mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith [hGk k] : Gf (lam k) - B ≤ 0)
    show lam k + α * (Gf (lam k) - B) ≤ lam k
    linarith
  refine ⟨hmono, inv, ?_⟩
  have hbdd : BddBelow (Set.range lam) := ⟨lc, by rintro _ ⟨k, rfl⟩; exact (inv k).1⟩
  have hT := tendsto_atTop_ciInf hmono hbdd
  set L := ⨅ k, lam k with hL
  have hML : lc ≤ L := le_ciInf fun k => (inv k).1
  have hLM : L ≤ lc := by
    by_contra hc; push Not at hc
    have hLMx : Mx < L := lt_of_le_of_lt hMlc hc
    set η := B - Gf L
    have hη : 0 < η := by simp only [η]; linarith [above L hLMx]
    have hkL : ∀ k, L ≤ lam k := fun k => ciInf_le hbdd k
    have hdec : ∀ k, lam (k + 1) ≤ lam k - α * η := by
      intro k
      have hG := anti L (lam k) (hMx0.trans hLMx.le) (hkL k)
      have hu : lam k + α * (Gf (lam k) - B) ≤ lam k - α * η := by
        have : α * (Gf (lam k) - B) ≤ α * (-η) :=
          mul_le_mul_of_nonneg_left (by simp only [η]; linarith) hα.le
        linarith
      have heq := hstep k
      have hk1 := hkL (k + 1)
      have hmin := min_le_right hi (max lo (lam k + α * (N.G1 g (xs (lam k)) - B)))
      rw [← heq] at hmin
      rcases le_total (lam k + α * (Gf (lam k) - B)) lo with h | h
      · have : lam (k + 1) ≤ lo := hmin.trans (max_eq_left h).le
        linarith
      · have : lam (k + 1) ≤ lam k + α * (Gf (lam k) - B) := hmin.trans (max_eq_right h).le
        linarith
    have hlin : ∀ k : ℕ, lam k ≤ hi - k * (α * η) := by
      intro k
      induction k with
      | zero => rw [h0]; simp
      | succ k ih => have := hdec k; push_cast; linarith
    have hpos : 0 < α * η := mul_pos hα hη
    obtain ⟨n, hn⟩ := exists_nat_gt ((hi - L) / (α * η))
    have h2 : hi - L < n * (α * η) := by rw [div_lt_iff₀ hpos] at hn; linarith
    have := hlin n
    have := hkL n
    linarith
  rwa [le_antisymm hLM hML] at hT

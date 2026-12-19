-- Prove2me | solution 1 for ChoresWMMS.threshold_function_regularity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:36:16.995358+00:00
-- url     : https://prove2.me/submissions/4481a600-6bf9-49e3-9610-b57bf23baa87

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset Filter Topology

namespace ChoresWMMS.TFR

lemma omega_bounds {N : Type} [Fintype N] (w lam : N → ℝ) (hw : ∀ i, 0 < w i) (ω : ℝ → ℝ)
    (hω : ∀ t, ω t = if h : (univ.filter fun i => lam i ≤ t).Nonempty then
      (univ.filter fun i => lam i ≤ t).sup' h w else 0)
    (wstar : ℝ) (hws : ∀ i, w i ≤ wstar) (hws0 : 0 ≤ wstar) (t : ℝ) : 0 ≤ ω t ∧ ω t ≤ wstar := by
  rw [hω t]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    constructor
    · exact le_trans (hw i).le (Finset.le_sup' w hi)
    · exact Finset.sup'_le _ _ (fun j _ => hws j)
  · exact ⟨le_rfl, hws0⟩

lemma omega_top {N : Type} [Fintype N] (w lam : N → ℝ) (ω : ℝ → ℝ)
    (hω : ∀ t, ω t = if h : (univ.filter fun i => lam i ≤ t).Nonempty then
      (univ.filter fun i => lam i ≤ t).sup' h w else 0)
    (wstar : ℝ) (hws : ∀ i, w i ≤ wstar) (hws' : ∃ i, w i = wstar) (t : ℝ)
    (ht : ∀ i, lam i ≤ t) : ω t = wstar := by
  obtain ⟨i0, hi0⟩ := hws'
  have hne : (univ.filter fun i => lam i ≤ t).Nonempty := ⟨i0, by simp [ht i0]⟩
  rw [hω t, dif_pos hne]
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun j _ => hws j)
  · rw [← hi0]; exact Finset.le_sup' w (by simp [ht i0])

end ChoresWMMS.TFR

open ChoresWMMS.TFR

theorem solution {N M : Type} [Fintype N] [Fintype M] (w lam : N → ℝ) (hw : ∀ i, 0 < w i)
    (hlam : ∀ i, 0 ≤ lam i) (p : M → ℝ) (hp : ∀ h, 0 ≤ p h) (q : ℝ) (hq : 0 < q)
    (wstar : ℝ) (hws : ∀ i, w i ≤ wstar) (hws' : ∃ i, w i = wstar)
    (ω : ℝ → ℝ)
    (hω : ∀ t, ω t = if h : (univ.filter fun i => lam i ≤ t).Nonempty then
      (univ.filter fun i => lam i ≤ t).sup' h w else 0)
    (F Nq : ℝ → ℝ)
    (hF : ∀ t, F t = ∑ h, max (p h - q * t * ω t) 0)
    (hN : ∀ t, Nq t = q * t * ω t * ((univ.filter (fun h => q * t * ω t < p h)).card : ℝ)) :
    (∀ t, 0 < t → 0 ≤ Nq t ∧ Nq t ≤ q * (Fintype.card M) * wstar * t) ∧
    (∃ T, ∀ t, T ≤ t → ω t = wstar ∧ Nq t = 0 ∧ F t = 0) ∧
    Tendsto F (𝓝[>] 0) (𝓝 (∑ h, p h)) := by
  obtain ⟨i0, hi0⟩ := hws'
  have hws0 : 0 < wstar := hi0 ▸ hw i0
  have hωb := omega_bounds w lam hw ω hω wstar hws hws0.le
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨h0, h1⟩ := hωb t
    have hc : ((univ.filter (fun h => q * t * ω t < p h)).card : ℝ) ≤ Fintype.card M := by
      exact_mod_cast Finset.card_le_univ _
    have hc0 : (0 : ℝ) ≤ ((univ.filter (fun h => q * t * ω t < p h)).card : ℝ) := by positivity
    rw [hN t]
    have hqt : 0 ≤ q * t := by positivity
    constructor
    · exact mul_nonneg (mul_nonneg hqt h0) hc0
    · have e1 : q * t * ω t ≤ q * t * wstar := mul_le_mul_of_nonneg_left h1 hqt
      calc q * t * ω t * ((univ.filter (fun h => q * t * ω t < p h)).card : ℝ)
          ≤ q * t * wstar * (Fintype.card M) :=
            mul_le_mul e1 hc hc0 (by positivity)
        _ = q * (Fintype.card M) * wstar * t := by ring
  · -- beyond all multipliers and all prices
    set Λ : ℝ := ∑ i, lam i with hΛ
    set Pm : ℝ := ∑ h, p h with hPm
    have hlamΛ : ∀ i, lam i ≤ Λ := fun i =>
      Finset.single_le_sum (f := lam) (fun j _ => hlam j) (mem_univ i)
    have hpPm : ∀ h, p h ≤ Pm := fun h =>
      Finset.single_le_sum (f := p) (fun j _ => hp j) (mem_univ h)
    refine ⟨max Λ ((Pm + 1) / (q * wstar)), fun t ht => ?_⟩
    have htΛ : Λ ≤ t := le_trans (le_max_left _ _) ht
    have htP : (Pm + 1) / (q * wstar) ≤ t := le_trans (le_max_right _ _) ht
    have hωt : ω t = wstar := omega_top w lam ω hω wstar hws ⟨i0, hi0⟩ t
      (fun i => le_trans (hlamΛ i) htΛ)
    have hqw : 0 < q * wstar := mul_pos hq hws0
    have hbig : Pm < q * t * ω t := by
      rw [hωt]
      have := (div_le_iff₀ hqw).mp htP
      nlinarith
    refine ⟨hωt, ?_, ?_⟩
    · rw [hN t]
      have : univ.filter (fun h => q * t * ω t < p h) = ∅ := by
        apply Finset.filter_false_of_mem
        intro h _
        have := hpPm h
        linarith
      rw [this]; simp
    · rw [hF t]
      apply Finset.sum_eq_zero
      intro h _
      have := hpPm h
      exact max_eq_right (by linarith)
  · -- `F t → P` as `t ↓ 0`
    have hg : Tendsto (fun t => q * t * ω t) (𝓝[>] 0) (𝓝 0) := by
      have hup : Tendsto (fun t : ℝ => q * t * wstar) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun t : ℝ => q * t * wstar) (𝓝 0) (𝓝 (q * 0 * wstar)) :=
          ((continuous_const.mul continuous_id).mul continuous_const).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have := (hωb t).1
        have ht' : (0 : ℝ) < t := ht
        positivity
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : (0 : ℝ) < t := ht
        exact mul_le_mul_of_nonneg_left (hωb t).2 (by positivity)
    have hcont : Continuous (fun x : ℝ => ∑ h, max (p h - x) 0) := by fun_prop
    have hlim := (hcont.tendsto 0).comp hg
    have hval : (∑ h, max (p h - 0) 0) = ∑ h, p h := by
      apply Finset.sum_congr rfl; intro h _; rw [sub_zero, max_eq_left (hp h)]
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards with t
    simp only [Function.comp, hF t]

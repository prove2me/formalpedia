-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_ergodic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:42:13.124504+00:00
-- url     : https://prove2.me/submissions/0283c3b4-1431-4117-9106-df6f4ceec474

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_6b.hex_0d.Thm_CarbonPricingTraffic_price_unit_rescaling_invariance
import Theorems.hex_5d.hex_87.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_ergodic

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : J → ℝ) (hα : ∀ j, 0 < α j)
    (hαC : ∑ j, α j * ∑ ip, g j ip ^ 2 ≤ 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))
    (n : ℕ) (hn : 0 < n) :
    let c := 2 * μ - ∑ j, α j * ∑ ip, g j ip ^ 2
    let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, xs (lam k) ip) / n
    (n : ℝ) * c * ∑ ip, (xbar ip - xstar ip) ^ 2 ≤ ∑ j, (lam 0 j - ls j) ^ 2 / α j ∧
    ∀ j, (n : ℝ) * c * (max 0 (Inst.totalExt (Inst.constExt g) j xbar - B j)) ^ 2 ≤
      (∑ ip, g j ip ^ 2) * ∑ j, (lam 0 j - ls j) ^ 2 / α j := by
  set w := α with hw'
  have hw := hα
  set s : J → ℝ := fun j => Real.sqrt (w j) with hs
  have hs0 : ∀ j, 0 < s j := fun j => Real.sqrt_pos.mpr (hw j)
  have hsne : ∀ j, s j ≠ 0 := fun j => (hs0 j).ne'
  have hss : ∀ j, s j * s j = w j := fun j => Real.mul_self_sqrt (hw j).le
  have hres := fun l => price_unit_rescaling_invariance N τ g s hsne l
  have hWE : ∀ l : J → ℝ, N.WE τ (Inst.constExt (fun j ip => s j * g j ip)) l =
      N.WE τ (Inst.constExt g) (fun j => s j * l j) := by
    intro l
    have e : l = fun j => (s j * l j) / s j := funext fun j => by field_simp [hsne j]
    conv_lhs => rw [e]
    exact (hres _).1
  have hG : ∀ j x, Inst.totalExt (Inst.constExt (fun j ip => s j * g j ip)) j x =
      s j * Inst.totalExt (Inst.constExt g) j x := (hres ls).2
  have hsl : ∀ l : J → ℝ, (fun j => s j * (l j / s j)) = l := fun l =>
    funext fun j => by field_simp [hsne j]
  have eC : ∑ j, ∑ ip, (s j * g j ip) ^ 2 = ∑ j, w j * ∑ ip, g j ip ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ip _ => by rw [← hss j]; ring
  have h := section_7_multi_pollutant_trial_and_error_ergodic N τ μ hμ hsm
    (fun j ip => s j * g j ip) (fun j => s j * B j) 1 one_pos (by rw [eC, one_mul]; exact hαC)
    (fun l => xs (fun j => s j * l j))
    (fun l hl => by
      rw [hWE]; exact hxs _ fun j => mul_nonneg (hs0 j).le (hl j))
    (fun j => ls j / s j) (fun j => div_nonneg (hls j) (hs0 j).le) xstar
    (by rw [hWE, hsl]; exact hxstar)
    (fun j => by rw [hG]; exact mul_le_mul_of_nonneg_left (hB j) (hs0 j).le)
    (fun j => by
      rw [hG]
      have e : ls j / s j * (s j * B j - s j * Inst.totalExt (Inst.constExt g) j xstar) =
          ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) := by
        field_simp [hsne j]
      rw [e]; exact hcs j)
    (fun k j => lam k j / s j) (fun j => div_nonneg (h0 j) (hs0 j).le)
    (fun k j => by
      simp only [hsl]
      rw [hG, hstep k j, ← max_div_div_right (hs0 j).le, zero_div]
      congr 1
      rw [← hss j]; field_simp [hsne j])
    n hn
  have e2 : ∑ j, (lam 0 j / s j - ls j / s j) ^ 2 = ∑ j, (lam 0 j - ls j) ^ 2 / w j :=
    Finset.sum_congr rfl fun j _ => by rw [← hss j]; field_simp [hsne j]
  simp only [hsl, e2, eC, one_mul, hG] at h
  intro c xbar
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun j => ?_⟩
  have h2j := h2 j
  have em : max 0 (s j * Inst.totalExt (Inst.constExt g) j xbar - s j * B j) =
      s j * max 0 (Inst.totalExt (Inst.constExt g) j xbar - B j) := by
    rw [← mul_sub, mul_max_of_nonneg _ _ (hs0 j).le, mul_zero]
  have eg : ∑ ip, (s j * g j ip) ^ 2 = w j * ∑ ip, g j ip ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ip _ => by rw [← hss j]; ring
  rw [em, eg] at h2j
  have hsq : s j ^ 2 = w j := by rw [sq]; exact hss j
  have h3 : w j * ((n : ℝ) * c * (max 0 (Inst.totalExt (Inst.constExt g) j xbar - B j)) ^ 2) ≤
      w j * ((∑ ip, g j ip ^ 2) * ∑ j, (lam 0 j - ls j) ^ 2 / w j) := by
    have : (n : ℝ) * c * (s j * max 0 (Inst.totalExt (Inst.constExt g) j xbar - B j)) ^ 2 =
        w j * ((n : ℝ) * c * (max 0 (Inst.totalExt (Inst.constExt g) j xbar - B j)) ^ 2) := by
      rw [mul_pow, hsq]; ring
    rw [← this]
    calc _ ≤ _ := h2j
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 (hw j)

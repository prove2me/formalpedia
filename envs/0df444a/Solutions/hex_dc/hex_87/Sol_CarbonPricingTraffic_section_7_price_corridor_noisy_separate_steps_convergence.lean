-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:37:02.805766+00:00
-- url     : https://prove2.me/submissions/c52a149c-b8f2-4590-8412-72b28a9b6f69

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_6b.hex_0d.Thm_CarbonPricingTraffic_price_unit_rescaling_invariance
import Theorems.hex_97.hex_38.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_convergence

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hlohi : ∀ j, lo j ≤ hi j) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, w j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j))))
    (hnoise : Summable fun k =>
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧
      xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → B j ≤ Inst.totalExt (Inst.constExt g) j xb) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xb ≤ B j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xb ip) ^ 2) Filter.atTop (nhds 0) := by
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
      s j * Inst.totalExt (Inst.constExt g) j x := (hres (fun _ => 0)).2
  have hsl : ∀ l : J → ℝ, (fun j => s j * (l j / s j)) = l := fun l =>
    funext fun j => by field_simp [hsne j]
  have eC : ∑ j, ∑ ip, (s j * g j ip) ^ 2 = ∑ j, w j * ∑ ip, g j ip ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ip _ => by rw [← hss j]; ring
  have h := section_7_price_corridor_noisy_convergence N τ hτ μ hμ hsm
    (fun j ip => s j * g j ip) (fun j => s j * B j) (fun j => lo j / s j) (fun j => hi j / s j)
    (fun j => div_nonneg (hlo j) (hs0 j).le)
    (fun j => div_le_div_of_nonneg_right (hlohi j) (hs0 j).le)
    α hα (by rw [eC]; exact hαC)
    (fun l => xs (fun j => s j * l j))
    (fun l hl => by
      rw [hWE]; exact hxs _ fun j => mul_nonneg (hs0 j).le (hl j))
    (fun k j => lam k j / s j) (fun j => div_nonneg (h0 j) (hs0 j).le)
    (fun k j => s j * obs k j)
    (fun k j => by
      rw [hstep k j, ← min_div_div_right (hs0 j).le, ← max_div_div_right (hs0 j).le]
      congr 2
      rw [← hss j]; field_simp [hsne j])
    (by
      simp only [hsl, hG]
      refine hnoise.congr fun k => ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hss j]; ring)
  obtain ⟨lb, xb, hlb, hxb, hup, hdown, hlam, hflow⟩ := h
  simp only [hsl] at hflow
  refine ⟨fun j => s j * lb j, xb, fun j => ?_, (hWE lb) ▸ hxb, fun j hj => ?_, fun j hj => ?_,
    ?_, hflow⟩
  · obtain ⟨h1, h2⟩ := hlb j
    rw [div_le_iff₀ (hs0 j)] at h1
    rw [le_div_iff₀ (hs0 j)] at h2
    exact ⟨by linarith, by linarith⟩
  · have h1 : lo j / s j < lb j := by rw [div_lt_iff₀ (hs0 j)]; linarith
    have := hup j h1
    rw [hG] at this
    exact le_of_mul_le_mul_left this (hs0 j)
  · have h1 : lb j < hi j / s j := by rw [lt_div_iff₀ (hs0 j)]; linarith
    have := hdown j h1
    rw [hG] at this
    exact le_of_mul_le_mul_left this (hs0 j)
  · rw [tendsto_pi_nhds] at hlam ⊢
    intro j
    have := (hlam j).const_mul (s j)
    simpa only [mul_div_cancel₀ _ (hsne j)] using this

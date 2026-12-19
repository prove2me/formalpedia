-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_price_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:37:02.580472+00:00
-- url     : https://prove2.me/submissions/71a26986-208e-463d-8bef-1e98f69ded04

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_6b.hex_0d.Thm_CarbonPricingTraffic_price_unit_rescaling_invariance
import Theorems.hex_6c.hex_cc.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_price_convergence

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) B y)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, w j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * w j * (obs k j - B j)))
    (hnoise : Summable fun k =>
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, 0 ≤ lb j) ∧ xb ∈ N.WE τ (Inst.constExt g) lb ∧
      N.Respects (Inst.constExt g) B xb ∧
      (∀ j, lb j * (Inst.totalExt (Inst.constExt g) j xb - B j) = 0) ∧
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
  have hresp : ∀ y, N.Respects (Inst.constExt (fun j ip => s j * g j ip)) (fun j => s j * B j) y ↔
      N.Respects (Inst.constExt g) B y := by
    intro y
    simp only [Inst.Respects, hG]
    exact forall_congr' fun j => mul_le_mul_iff_of_pos_left (hs0 j)
  have eC : ∑ j, ∑ ip, (s j * g j ip) ^ 2 = ∑ j, w j * ∑ ip, g j ip ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ip _ => by rw [← hss j]; ring
  obtain ⟨y0, hy0, hy0r⟩ := hfeas
  have h := section_7_multi_pollutant_trial_and_error_noisy_price_convergence N τ hτ μ hμ hsm
    (fun j ip => s j * g j ip) (fun j => s j * B j) ⟨y0, hy0, (hresp y0).2 hy0r⟩
    α hα (by rw [eC]; exact hαC)
    (fun l => xs (fun j => s j * l j))
    (fun l hl => by
      rw [hWE]; exact hxs _ fun j => mul_nonneg (hs0 j).le (hl j))
    (fun k j => lam k j / s j) (fun j => div_nonneg (h0 j) (hs0 j).le)
    (fun k j => s j * obs k j)
    (fun k j => by
      rw [hstep k j, ← max_div_div_right (hs0 j).le, zero_div]
      congr 1
      rw [← hss j]; field_simp [hsne j])
    (by
      simp only [hsl, hG]
      refine hnoise.congr fun k => ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hss j]; ring)
  obtain ⟨lb, xb, hlb, hxb, hxbr, hcs, hlam, hflow⟩ := h
  simp only [hsl] at hflow
  refine ⟨fun j => s j * lb j, xb, fun j => mul_nonneg (hs0 j).le (hlb j), (hWE lb) ▸ hxb,
    (hresp xb).1 hxbr, fun j => ?_, ?_, hflow⟩
  · have := hcs j
    rw [hG] at this
    have e : s j * lb j * (Inst.totalExt (Inst.constExt g) j xb - B j) =
        lb j * (s j * Inst.totalExt (Inst.constExt g) j xb - s j * B j) := by ring
    rw [e, this]
  · rw [tendsto_pi_nhds] at hlam ⊢
    intro j
    have := (hlam j).const_mul (s j)
    simpa only [mul_div_cancel₀ _ (hsne j)] using this

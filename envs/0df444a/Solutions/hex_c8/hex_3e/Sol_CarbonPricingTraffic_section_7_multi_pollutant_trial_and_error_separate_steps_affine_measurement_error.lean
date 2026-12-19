-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_affine_measurement_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:18:07.817516+00:00
-- url     : https://prove2.me/submissions/e95ac4db-224c-47b6-9ddf-9cc10179b2e5

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_09.hex_2c.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_proportional_measurement_error

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (c : J → ℝ) (hc : ∀ j, 0 < c j) (b : J → ℝ)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) (fun j => (B j - b j) / c j) y)
    (α : J → ℝ) (hα : ∀ j, 0 < α j) (hαC : ∑ j, α j * c j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hobs : ∀ k j, obs k j = c j * Inst.totalExt (Inst.constExt g) j (xs (lam k)) + b j)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α j * (obs k j - B j))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, 0 ≤ lb j) ∧ xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, Inst.totalExt (Inst.constExt g) j xb ≤ (B j - b j) / c j) ∧
      (∀ j, lb j * (Inst.totalExt (Inst.constExt g) j xb - (B j - b j) / c j) = 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
        (nhds (c j * Inst.totalExt (Inst.constExt g) j xb + b j))) ∧
      (∀ j, 0 < lb j → Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds ((B j - b j) / c j))) ∧
      (∀ j, 0 < lb j → Filter.Tendsto (fun k => obs k j) Filter.atTop (nhds (B j))) := by
  obtain ⟨lb, xb, hlb, hxb, hxbr, hcs, hlam, hGt, hobsT, hex, hexo⟩ :=
    section_7_multi_pollutant_trial_and_error_separate_steps_proportional_measurement_error N τ hτ μ hμ
      hsm g (fun j => B j - b j) c hc hfeas α hα hαC xs hxs lam h0 (fun k j => obs k j - b j)
      (fun k j => by rw [hobs k j]; ring)
      (fun k j => by rw [hstep k j]; congr 3; ring)
  refine ⟨lb, xb, hlb, hxb, hxbr, hcs, hlam, hGt, fun j => ?_, hex, fun j hj => ?_⟩
  · have := (hobsT j).add_const (b j)
    simpa using this
  · have := (hexo j hj).add_const (b j)
    simpa using this

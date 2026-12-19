-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_moving_corridor_flow_emission_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:43:27.012502+00:00
-- url     : https://prove2.me/submissions/4b126521-4941-485b-9bb0-75790d6ef701

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_5e.hex_90.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_moving_corridor_convergence
import Theorems.hex_79.hex_bc.Thm_CarbonPricingTraffic_section_7_flow_emission_convergence_of_price_convergence

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lok hik : ℕ → J → ℝ) (hlok : ∀ k j, 0 ≤ lok k j) (hlohik : ∀ k j, lok k j ≤ hik k j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hik k j) (max (lok k j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))))
    (hlolim : Filter.Tendsto lok Filter.atTop (nhds lo))
    (hhilim : Filter.Tendsto hik Filter.atTop (nhds hi)) :
    Filter.Tendsto (fun k => xs (lam k)) Filter.atTop (nhds xstar) ∧
    (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k))) Filter.atTop
      (nhds (Inst.totalExt (Inst.constExt g) j xstar))) ∧
    (∀ ε > 0, ∀ᶠ k in Filter.atTop, ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j + ε) ∧
    (∀ ε > 0, ∀ᶠ k in Filter.atTop, ∀ j, lo j < ls j → B j - ε ≤ Inst.totalExt (Inst.constExt g) j (xs (lam k))) := by
  have hl := (section_7_price_corridor_separate_steps_moving_corridor_convergence N τ μ hμ hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hκ0 hακ hαC lok hik hlok hlohik lam h0 hstep hlolim hhilim).2
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k =>
      rw [hstep k j]
      exact le_min ((hlok k j).trans (hlohik k j)) ((hlok k j).trans (le_max_left _ _))
  have hbr := section_7_flow_emission_convergence_of_price_convergence N τ μ hμ hsm g ls xstar hxstar lam (fun k => xs (lam k))
    (fun k => hxs (lam k) (hnn k)) hl
  refine ⟨hbr.2.1, hbr.2.2, fun ε hε => ?_, fun ε hε => ?_⟩
  · rw [Filter.eventually_all]
    intro j
    filter_upwards [(hbr.2.2 j).eventually (gt_mem_nhds (show (Inst.totalExt (Inst.constExt g) j xstar) < Inst.totalExt (Inst.constExt g) j xstar + ε by linarith))] with k hk
    intro hj
    linarith [hdown j hj]
  · rw [Filter.eventually_all]
    intro j
    filter_upwards [(hbr.2.2 j).eventually (lt_mem_nhds (show Inst.totalExt (Inst.constExt g) j xstar - ε < (Inst.totalExt (Inst.constExt g) j xstar) by linarith))] with k hk
    intro hj
    linarith [hup j hj]

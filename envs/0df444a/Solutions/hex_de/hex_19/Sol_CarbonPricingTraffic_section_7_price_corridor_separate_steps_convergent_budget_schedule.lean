-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_convergent_budget_schedule
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:26:45.706159+00:00
-- url     : https://prove2.me/submissions/f07eb938-d7c0-4ebd-8f5c-ca223a864a96

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_5d.hex_02.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_vanishing_noise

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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (Bs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - Bs k j))))
    (hBs : Filter.Tendsto (fun k => Real.sqrt (∑ j, w j * (Bs k j - B j) ^ 2))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds ls) := by
  exact section_7_price_corridor_noisy_separate_steps_vanishing_noise N τ μ hμ hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hκ0 hακ hαC lam h0
    (fun k j => Inst.totalExt (Inst.constExt g) j (xs (lam k)) + (B j - Bs k j))
    (fun k j => by rw [hstep k j]; congr 4; ring)
    (hBs.congr fun k => by
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring)

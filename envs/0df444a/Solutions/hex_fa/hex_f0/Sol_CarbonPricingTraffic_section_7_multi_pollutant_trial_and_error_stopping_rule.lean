-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_stopping_rule
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:29:19.214344+00:00
-- url     : https://prove2.me/submissions/114dae64-1ad8-417d-bf53-f3e71fb32b1b

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_00.hex_92.Thm_CarbonPricingTraffic_section_7_multi_pollutant_residual_error_bound
import Theorems.hex_a4.hex_f5.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_update_decay

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ ε > 0,
      (∀ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤ (1 - Real.sqrt (1 - α * κ)) * ε →
        Real.sqrt (∑ j, (lam n j - ls j) ^ 2) ≤ ε) ∧
      (∃ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤ (1 - Real.sqrt (1 - α * κ)) * ε) := by
  intro ε hε
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  set q := Real.sqrt (1 - α * κ) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]
    have : 0 < α * κ := mul_pos hα hκ0
    linarith
  have h1q : 0 < 1 - q := by linarith
  refine ⟨fun n hn => ?_, ?_⟩
  · -- the residual certifies the distance
    have hres := section_7_multi_pollutant_residual_error_bound N τ μ hμ hsm g B xs hxs ls hls xstar
      hxstar hB hcs κ hκ α hα hακ hαC (lam n) (hnn n)
    have hP : ∀ j, max 0 (lam n j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j)) =
        lam (n + 1) j := fun j => (hstep n j).symm
    simp only [hP] at hres
    have h2 : (1 - q) * Real.sqrt (∑ j, (lam n j - ls j) ^ 2) ≤ (1 - q) * ε := hres.trans hn
    exact le_of_mul_le_mul_left h2 h1q
  · -- the updates become small
    have hdec := section_7_multi_pollutant_trial_and_error_update_decay N τ μ hμ hsm g B xs hxs ls hls
      xstar hxstar hB hcs κ hκ α hα hακ hαC lam h0 hstep
    set s0 := Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) with hs0
    have ht : Filter.Tendsto (fun n : ℕ => (1 + q) * q ^ n * s0) Filter.atTop (nhds 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (1 + q)).mul_const s0
      simpa using this
    have hpos : 0 < (1 - q) * ε := mul_pos h1q hε
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp ht) _ hpos
    refine ⟨N0, ?_⟩
    have h := hN0 N0 le_rfl
    rw [Real.dist_eq, sub_zero] at h
    exact (hdec N0).trans (le_of_lt (lt_of_abs_lt h))

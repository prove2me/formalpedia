-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_horizon_step_primal_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:23:33.948754+00:00
-- url     : https://prove2.me/submissions/bdf5005e-6ecb-4e97-9142-598219adc5d0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_00.hex_d0.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_ergodic_potential_gap
import Theorems.hex_2a.hex_50.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_ergodic_budget_violation

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (M : ℝ) (hM : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2 ≤ M)
    (n : ℕ) (hn : 0 < n) (c : ℝ) (hc : 0 < c)
    (hcC : c * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ * Real.sqrt n)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + c / Real.sqrt n * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, xs (lam k) ip) / n
    xbar ∈ N.feasible ∧
    Φ xbar - Φ xstar ≤ ((∑ j, lam 0 j ^ 2) / c + c * M) / (2 * Real.sqrt n) ∧
    ∀ j, Inst.totalExt (Inst.constExt g) j xbar - B j ≤
      2 * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) / (c * Real.sqrt n) := by
  intro xbar
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt n := ⟨_, rfl⟩
  rw [← hsdef] at hcC hstep ⊢
  have hs : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.2 hnpos
  have hss : s * s = n := by rw [hsdef]; exact Real.mul_self_sqrt hnpos.le
  have hα : 0 < c / s := div_pos hc hs
  have hαC : c / s * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]; linarith
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  -- the ergodic potential gap with α = c / √n
  have hpot : (n : ℝ) * (Φ xbar - Φ xstar) ≤ (∑ j, lam 0 j ^ 2) / (2 * (c / s)) +
      c / s / 2 * ∑ k ∈ Finset.range n, ∑ j,
        (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) ^ 2 :=
    section_7_multi_pollutant_trial_and_error_ergodic_potential_gap N τ Φ hΦ g B xs hxs ls hls xstar
      hxstar hB hcs (c / s) hα lam h0 hstep n hn
  -- the ergodic budget violation with α = c / √n
  obtain ⟨hfeas, hbud⟩ := section_7_multi_pollutant_trial_and_error_ergodic_budget_violation N τ μ hμ
    hsm g B xs hxs ls hls xstar hxstar hB hcs (c / s) hα hαC lam h0 hstep n hn
  -- the accumulated squared excess is at most n M
  have hsum : ∑ k ∈ Finset.range n, ∑ j,
      (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) ^ 2 ≤ n * M := by
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) => hM (lam k) (hnn k)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
  refine ⟨hfeas, ?_, fun j => ?_⟩
  · have h1 : (n : ℝ) * (Φ xbar - Φ xstar) ≤ (∑ j, lam 0 j ^ 2) / (2 * (c / s)) + c / s / 2 * (n * M) :=
      hpot.trans (by gcongr)
    have e1 : (∑ j, lam 0 j ^ 2) / (2 * (c / s)) + c / s / 2 * (n * M) =
        (n : ℝ) * (((∑ j, lam 0 j ^ 2) / c + c * M) / (2 * s)) := by
      rw [← hss]; field_simp
    rw [e1] at h1
    exact le_of_mul_le_mul_left h1 hnpos
  · have h1 := hbud j
    have e1 : (n : ℝ) * (c / s) * (Inst.totalExt (Inst.constExt g) j xbar - B j) =
        (c * s) * (Inst.totalExt (Inst.constExt g) j xbar - B j) := by
      rw [← hss]; field_simp
    rw [e1] at h1
    rw [le_div_iff₀ (mul_pos hc hs)]
    linarith

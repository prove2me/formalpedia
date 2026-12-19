-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_noisy_delayed_compliance_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:18:15.787087+00:00
-- url     : https://prove2.me/submissions/432bcfc4-4add-4ae3-9f12-7194067ef68b

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_6e.hex_e2.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_noisy_delayed_measurement
import Theorems.hex_d9.hex_5a.Thm_CarbonPricingTraffic_lemma_4_1_weighted_lipschitz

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
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (d : ℕ) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * w j * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k, Real.sqrt (∑ j, w j *
      (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam (k - d)))) ^ 2) ≤ V)
    (q β : ℝ) (hq : q = Real.sqrt (1 - α * κ))
    (hβ : β = α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) (hlt : q + 2 * β < 1)
    (Bcap : J → ℝ) (R0 : ℝ) (hR0 : Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) ≤ R0)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ : (q + β) * ρ ^ d + β ≤ ρ ^ (d + 1)) :
    ∀ n j, ls j < hi j → Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g i ip ^ 2) / μ * (ρ ^ n * R0 + α * V / (1 - q - 2 * β)) ≤ Bcap j - B j →
      Inst.totalExt (Inst.constExt g) j (xs (lam n)) ≤ Bcap j := by
  intro n j hj hcert
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k =>
      rw [hstep k j]
      exact le_min ((hlo j).trans ((hlsb j).1.trans (hlsb j).2)) ((hlo j).trans (le_max_left _ _))
  have hlr := (section_7_price_corridor_separate_steps_noisy_delayed_measurement N τ μ hμ hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0 d obs hstep V hV q β hq hβ hlt).1 ρ hρ0 hρ1 hρ n
  have hs : Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤ ρ ^ n * R0 + α * V / (1 - q - 2 * β) := by
    have h1 : ρ ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) ≤ ρ ^ n * R0 :=
      mul_le_mul_of_nonneg_left hR0 (pow_nonneg hρ0.le n)
    linarith
  have hW := (lemma_4_1_weighted_lipschitz N τ μ hμ hsm g w hw ls (lam n) xstar (xs (lam n)) hxstar
    (hxs (lam n) (hnn n))).2 j
  have hL0 : 0 ≤ Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g i ip ^ 2) / μ := by positivity
  have h4 : Inst.totalExt (Inst.constExt g) j (xs (lam n)) - Inst.totalExt (Inst.constExt g) j xstar ≤
      Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g i ip ^ 2) / μ * Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    have := mul_le_mul_of_nonneg_left (le_abs_self (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - Inst.totalExt (Inst.constExt g) j xstar)) hμ.le
    linarith
  have h5 := mul_le_mul_of_nonneg_left hs hL0
  have h6 := hdown j hj
  linarith

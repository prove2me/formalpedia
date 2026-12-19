-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_linear_rate_emission_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:01:17.518196+00:00
-- url     : https://prove2.me/submissions/a70e11fe-86ed-4d42-9de7-21874d313198

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_23.hex_57.Thm_CarbonPricingTraffic_section_7_price_corridor_linear_rate

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n j, μ ^ 2 * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
        Inst.totalExt (Inst.constExt g) j xstar) ^ 2 ≤
      (∑ ip, g j ip ^ 2) * (∑ j, ∑ ip, g j ip ^ 2) * ((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2) := by
  intro n j
  have hlohi : ∀ j, lo j ≤ hi j := fun j => (hlsb j).1.trans (hlsb j).2
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact (hlo j).trans (le_min (hlohi j) (le_max_left _ _))
  have hrate := section_7_price_corridor_linear_rate N τ μ hμ hsm g B xs hxs ls xstar hxstar lo hi
    hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0 hstep n
  set C := ∑ j, ∑ ip, g j ip ^ 2 with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set E := ∑ ip, (xs (lam n) ip - xstar ip) ^ 2 with hE
  set Dn := ∑ j, (lam n j - ls j) ^ 2 with hDn
  have hgj0 : 0 ≤ ∑ ip, g j ip ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- emission deviation by Cauchy–Schwarz
  have hd : Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
      Inst.totalExt (Inst.constExt g) j xstar = ∑ ip, g j ip * (xs (lam n) ip - xstar ip) := by
    simp only [Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
  have hG : (Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
      Inst.totalExt (Inst.constExt g) j xstar) ^ 2 ≤ (∑ ip, g j ip ^ 2) * E := by
    rw [hd]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  -- flow error by Lemma 4.1
  have hEb : μ ^ 2 * E ≤ Dn * C := by
    have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls (lam n) xstar (xs (lam n))
      hxstar (hxs _ (hnn n))).2
    have h2 : ∑ ip, (∑ j, (lam n j - ls j) * g j ip) ^ 2 ≤ Dn * C := by
      calc ∑ ip, (∑ j, (lam n j - ls j) * g j ip) ^ 2
          ≤ ∑ ip, (Dn * ∑ j, g j ip ^ 2) :=
            Finset.sum_le_sum fun ip _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = Dn * ∑ ip, ∑ j, g j ip ^ 2 := by rw [Finset.mul_sum]
        _ = Dn * C := by rw [hC, Finset.sum_comm]
    change μ ^ 2 * E ≤ _ at h
    linarith
  have h1 : μ ^ 2 * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
      Inst.totalExt (Inst.constExt g) j xstar) ^ 2 ≤ (∑ ip, g j ip ^ 2) * (μ ^ 2 * E) := by
    have := mul_le_mul_of_nonneg_left hG (sq_nonneg μ)
    linarith [this, show μ ^ 2 * ((∑ ip, g j ip ^ 2) * E) = (∑ ip, g j ip ^ 2) * (μ ^ 2 * E) by ring]
  have h2 : (∑ ip, g j ip ^ 2) * (μ ^ 2 * E) ≤ (∑ ip, g j ip ^ 2) * (Dn * C) :=
    mul_le_mul_of_nonneg_left hEb hgj0
  have h3 : (∑ ip, g j ip ^ 2) * (Dn * C) ≤
      (∑ ip, g j ip ^ 2) * (((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2) * C) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrate hC0) hgj0
  have e : (∑ ip, g j ip ^ 2) * (((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2) * C) =
      (∑ ip, g j ip ^ 2) * C * ((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2) := by ring
  linarith

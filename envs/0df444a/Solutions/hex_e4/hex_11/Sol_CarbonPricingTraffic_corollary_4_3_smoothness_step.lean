-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_3_smoothness_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:21:26.035304+00:00
-- url     : https://prove2.me/submissions/bb0f551e-eddd-419d-9aa4-b429f3f19b8d

import Mathlib
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic.Beta43

open Set

lemma rpow_split {d : ℝ} (hd : 0 < d) :
    (d + 1) ^ ((d + 1) / d) = (d + 1) * (d + 1) ^ (1 / d) := by
  rw [show (d + 1) / d = 1 + 1 / d by field_simp, Real.rpow_add (by linarith), Real.rpow_one]

lemma beta_eq {d : ℝ} (hd : 0 < d) :
    betaFn d = d / (d + 1) * Real.exp (-(Real.log (d + 1) / d)) := by
  unfold betaFn
  rw [if_neg hd.ne', rpow_split hd, Real.rpow_def_of_pos (by linarith), Real.exp_neg]
  field_simp

lemma log_ratio_anti {κ d : ℝ} (hκ : 0 < κ) (hκd : κ ≤ d) :
    Real.log (d + 1) / d ≤ Real.log (κ + 1) / κ := by
  have hd : 0 < d := lt_of_lt_of_le hκ hκd
  have hc : (1 - κ / d) • Real.log 1 + (κ / d) • Real.log (d + 1) ≤
      Real.log ((1 - κ / d) • (1 : ℝ) + (κ / d) • (d + 1)) :=
    strictConcaveOn_log_Ioi.concaveOn.2 (by norm_num : (1 : ℝ) ∈ Ioi 0)
      (by simp only [mem_Ioi]; linarith)
      (by rw [sub_nonneg, div_le_one hd]; exact hκd) (by positivity) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at hc
  have e : 1 - κ / d + κ / d * (d + 1) = κ + 1 := by field_simp; ring
  rw [e] at hc
  rw [div_le_div_iff₀ hd hκ]
  have := mul_le_mul_of_nonneg_left hc hd.le
  rw [show d * (κ / d * Real.log (d + 1)) = κ * Real.log (d + 1) by field_simp] at this
  linarith

lemma beta_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ betaFn d := by
  rcases hd.lt_or_eq with h | h
  · rw [beta_eq h]; positivity
  · subst h; simp [betaFn]

lemma beta_lt_one {d : ℝ} (hd : 0 ≤ d) : betaFn d < 1 := by
  rcases hd.lt_or_eq with h | h
  · rw [beta_eq h]
    have h1 : d / (d + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h2 : Real.exp (-(Real.log (d + 1) / d)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact div_nonneg (Real.log_nonneg (by linarith)) h.le
    have h3 : 0 ≤ d / (d + 1) := by positivity
    nlinarith [Real.exp_pos (-(Real.log (d + 1) / d))]
  · subst h; simp [betaFn]

lemma beta_mono {κ d : ℝ} (hκ : 0 ≤ κ) (hκd : κ ≤ d) : betaFn κ ≤ betaFn d := by
  rcases hκ.lt_or_eq with h | h
  · have hd : 0 < d := lt_of_lt_of_le h hκd
    rw [beta_eq h, beta_eq hd]
    have h1 : κ / (κ + 1) ≤ d / (d + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have h2 : Real.exp (-(Real.log (κ + 1) / κ)) ≤ Real.exp (-(Real.log (d + 1) / d)) :=
      Real.exp_le_exp.2 (neg_le_neg (log_ratio_anti h hκd))
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  · subst h; rw [show betaFn 0 = 0 by simp [betaFn]]; exact beta_nonneg hκd


theorem main (κ d : ℝ) :
    (0 ≤ d → 0 ≤ betaFn d ∧ betaFn d < 1) ∧
    (0 ≤ κ → κ ≤ d → betaFn κ ≤ betaFn d) ∧
    (0 < κ → ((κ + 1) ^ (1 / κ)) ^ κ = κ + 1 ∧
      κ / (κ + 1) ^ (1 / κ) = betaFn κ * (κ + 1)) := by
  refine ⟨fun hd => ⟨beta_nonneg hd, beta_lt_one hd⟩, fun hκ hκd => beta_mono hκ hκd, fun hκp => ?_⟩
  have hs : 0 < (κ + 1) ^ (1 / κ) := Real.rpow_pos_of_pos (by linarith) _
  have hsκ : ((κ + 1) ^ (1 / κ)) ^ κ = κ + 1 := by
    rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hκp.ne', Real.rpow_one]
  refine ⟨hsκ, ?_⟩
  unfold betaFn
  rw [if_neg hκp.ne', rpow_split hκp]
  field_simp

end CarbonPricingTraffic.Beta43

open CarbonPricingTraffic in
theorem solution {P κs : Type} [Fintype P] (K : Finset κs) (deg : κs → ℝ)
    (d : ℝ) (Ψk : κs → (P → ℝ) → ℝ) (gk : κs → (P → ℝ) → (P → ℝ)) (x y : P → ℝ)
    (hdeg : ∀ κ ∈ K, 0 ≤ deg κ ∧ deg κ ≤ d)
    (hgrad : ∀ κ ∈ K, ∀ s : ℝ, 0 < s → Ψk κ x + gk κ x ⬝ᵥ (s • y - x) ≤ Ψk κ (s • y))
    (hhom : ∀ κ ∈ K, ∀ s : ℝ, 0 < s → Ψk κ (s • y) = s ^ (deg κ + 1) * Ψk κ y)
    (heulx : ∀ κ ∈ K, gk κ x ⬝ᵥ x = (deg κ + 1) * Ψk κ x)
    (heuly : ∀ κ ∈ K, gk κ y ⬝ᵥ y = (deg κ + 1) * Ψk κ y)
    (hΨx : ∀ κ ∈ K, 0 ≤ Ψk κ x) :
    (∀ κ ∈ K, gk κ x ⬝ᵥ y ≤ gk κ y ⬝ᵥ y + betaFn (deg κ) * (gk κ x ⬝ᵥ x)) ∧
    (∑ κ ∈ K, gk κ x) ⬝ᵥ y ≤ (∑ κ ∈ K, gk κ y) ⬝ᵥ y + betaFn d * ((∑ κ ∈ K, gk κ x) ⬝ᵥ x) := by
  have step : ∀ κ ∈ K, gk κ x ⬝ᵥ y ≤ gk κ y ⬝ᵥ y + betaFn (deg κ) * (gk κ x ⬝ᵥ x) := by
    intro κ hκ
    have hgr := hgrad κ hκ
    have hho := hhom κ hκ
    have hex := heulx κ hκ
    have hey := heuly κ hκ
    have hdk := (hdeg κ hκ).1
    have hdot : ∀ s : ℝ, gk κ x ⬝ᵥ (s • y - x) = s * (gk κ x ⬝ᵥ y) - gk κ x ⬝ᵥ x := by
      intro s; rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rcases hdk.lt_or_eq with hpos | hzero
    · set k := deg κ with hk
      set s : ℝ := (k + 1) ^ (1 / k) with hs
      have hs0 : 0 < s := Real.rpow_pos_of_pos (by linarith) _
      obtain ⟨-, -, h3⟩ := CarbonPricingTraffic.Beta43.main k k
      obtain ⟨hsk, hks⟩ := h3 hpos
      have hpow : s ^ (k + 1) = (k + 1) * s := by
        rw [Real.rpow_add hs0, Real.rpow_one, hsk]
      have h1 := hgr s hs0
      rw [hho s hs0, hpow, hdot s] at h1
      -- s * gxy ≤ (k+1) s Ψy + k Ψx
      have h2 : s * (gk κ x ⬝ᵥ y) ≤ s * ((k + 1) * Ψk κ y) + k * Ψk κ x := by
        rw [hex] at h1; nlinarith
      have h3' : gk κ x ⬝ᵥ y ≤ (k + 1) * Ψk κ y + k / s * Ψk κ x := by
        have : gk κ x ⬝ᵥ y = (s * (gk κ x ⬝ᵥ y)) / s := by field_simp
        rw [this, div_le_iff₀ hs0]
        have e : ((k + 1) * Ψk κ y + k / s * Ψk κ x) * s
            = s * ((k + 1) * Ψk κ y) + k * Ψk κ x := by field_simp
        rw [e]; exact h2
      rw [hks] at h3'
      rw [hey, hex]; linarith
    · have hb : betaFn (deg κ) = 0 := by rw [← hzero]; simp [betaFn]
      have h1 := hgr 1 one_pos
      rw [hho 1 one_pos, Real.one_rpow, hdot 1] at h1
      rw [hb, hey, hex] at *
      rw [← hzero] at h1 hex hey ⊢
      rw [hex] at h1
      simp only [zero_add, one_mul, zero_mul, add_zero] at h1 ⊢
      linarith
  refine ⟨step, ?_⟩
  simp only [sum_dotProduct, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro κ hκ
  have h := step κ hκ
  have hβ := (CarbonPricingTraffic.Beta43.main (deg κ) d).2.1 (hdeg κ hκ).1 (hdeg κ hκ).2
  have hgx : 0 ≤ gk κ x ⬝ᵥ x := by
    rw [heulx κ hκ]; exact mul_nonneg (by linarith [(hdeg κ hκ).1]) (hΨx κ hκ)
  nlinarith

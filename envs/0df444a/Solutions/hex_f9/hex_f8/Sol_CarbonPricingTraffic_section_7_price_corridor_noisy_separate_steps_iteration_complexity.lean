-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_iteration_complexity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:05:10.351145+00:00
-- url     : https://prove2.me/submissions/78c3deae-4459-4379-8d0a-e09646c07cbb

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_87.hex_99.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_linear_rate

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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    ∀ ε > 0, ∀ n : ℕ,
      2 * Real.log (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) / ε) ≤ α * κ * n →
      Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤ ε + α * V / (1 - Real.sqrt (1 - α * κ)) := by
  have hrate := section_7_price_corridor_noisy_separate_steps_linear_rate N τ μ hμ hsm g B w hw xs hxs ls xstar hxstar
    lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0 obs hstep V hV
  set q := Real.sqrt (1 - α * κ) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]
    have : 0 < α * κ := mul_pos hα hκ0
    linarith
  have hV0 : 0 ≤ V := (Real.sqrt_nonneg _).trans (hV 0)
  have hgeom : ∀ n, ∑ i ∈ Finset.range n, q ^ i ≤ 1 / (1 - q) := by
    intro n
    have hne : q ≠ 1 := hq1.ne
    rw [geom_sum_eq hne n]
    have e : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 n]) (by linarith)
  intro ε hε n hn
  set s0 := Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) with hs0
  have hs00 : 0 ≤ s0 := Real.sqrt_nonneg _
  -- q ≤ exp(-ακ/2)
  have hqe : q ≤ Real.exp (-(α * κ / 2)) := by
    have h1 : 1 - α * κ ≤ Real.exp (-(α * κ)) := by
      have := Real.add_one_le_exp (-(α * κ)); linarith
    have h2 : Real.exp (-(α * κ)) = Real.exp (-(α * κ / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hq]
    calc Real.sqrt (1 - α * κ) ≤ Real.sqrt (Real.exp (-(α * κ / 2)) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [← h2]; exact h1)
      _ = Real.exp (-(α * κ / 2)) := Real.sqrt_sq (Real.exp_pos _).le
  have hqn : q ^ n * s0 ≤ ε := by
    have hpow : q ^ n ≤ Real.exp (-(α * κ * n / 2)) := by
      calc q ^ n ≤ Real.exp (-(α * κ / 2)) ^ n := pow_le_pow_left₀ hq0 hqe n
        _ = Real.exp (-(α * κ * n / 2)) := by rw [← Real.exp_nat_mul]; ring_nf
    rcases eq_or_lt_of_le hs00 with h | hpos
    · rw [← h, mul_zero]; exact hε.le
    · have hexp : Real.exp (-(α * κ * n / 2)) ≤ ε / s0 := by
        have h1 : Real.exp (-(α * κ * n / 2)) ≤ Real.exp (-Real.log (s0 / ε)) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg (Real.log _), Real.exp_log (div_pos hpos hε), inv_div] at h1
        exact h1
      calc q ^ n * s0 ≤ ε / s0 * s0 :=
            mul_le_mul_of_nonneg_right (hpow.trans hexp) hs00
        _ = ε := div_mul_cancel₀ ε hpos.ne'
  have h1 := hrate n
  have h2 : α * V * ∑ i ∈ Finset.range n, q ^ i ≤ α * V * (1 / (1 - q)) :=
    mul_le_mul_of_nonneg_left (hgeom n) (mul_nonneg hα.le hV0)
  have e : α * V * (1 / (1 - q)) = α * V / (1 - q) := by ring
  linarith

-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_noisy_stopping_rule_emission_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:59:51.393061+00:00
-- url     : https://prove2.me/submissions/6db8d1f0-6fbb-47a3-aa98-8485eac46f0e

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_f2.hex_2a.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_noisy_stopping_rule_flow_guarantee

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
    ∀ θ > 2 * α * V / (1 - Real.sqrt (1 - α * κ)),
      (∀ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤ θ →
        ∀ j, (1 - Real.sqrt (1 - α * κ)) * (μ * |Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
            Inst.totalExt (Inst.constExt g) j xstar|) ≤
          Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) * (θ + α * V)) ∧
      (∃ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤ θ) := by
  intro θ hθ
  have hstop := section_7_price_corridor_separate_steps_noisy_stopping_rule_flow_guarantee N τ μ hμ
    hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hκ0 hακ hαC lam h0 obs hstep
    V hV θ hθ
  refine ⟨fun n hn j => ?_, hstop.2⟩
  have hflow := hstop.1 n hn
  have hq1 : Real.sqrt (1 - α * κ) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have : 0 < α * κ := mul_pos hα hκ0
    linarith
  have h1q : 0 ≤ 1 - Real.sqrt (1 - α * κ) := by linarith
  set e := Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) with he
  set r := 1 - Real.sqrt (1 - α * κ) with hr
  have hd : Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
      Inst.totalExt (Inst.constExt g) j xstar = ∑ ip, g j ip * (xs (lam n) ip - xstar ip) := by
    simp only [Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
  have hcs1 : ∑ ip, g j ip * (xs (lam n) ip - xstar ip) ≤ Real.sqrt (∑ ip, g j ip ^ 2) * e :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hcs2 : ∑ ip, -g j ip * (xs (lam n) ip - xstar ip) ≤ Real.sqrt (∑ ip, (-g j ip) ^ 2) * e :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  simp only [neg_sq, neg_mul, Finset.sum_neg_distrib] at hcs2
  have habs : |Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
      Inst.totalExt (Inst.constExt g) j xstar| ≤ Real.sqrt (∑ ip, g j ip ^ 2) * e := by
    rw [hd, abs_le]
    constructor <;> linarith
  have h2 : r * (μ * |Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
      Inst.totalExt (Inst.constExt g) j xstar|) ≤ r * (μ * (Real.sqrt (∑ ip, g j ip ^ 2) * e)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs hμ.le) h1q
  have h3 : Real.sqrt (∑ ip, g j ip ^ 2) * (r * (μ * e)) ≤
      Real.sqrt (∑ ip, g j ip ^ 2) * (Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) * (θ + α * V)) :=
    mul_le_mul_of_nonneg_left hflow (Real.sqrt_nonneg _)
  have q1 : r * (μ * (Real.sqrt (∑ ip, g j ip ^ 2) * e)) =
      Real.sqrt (∑ ip, g j ip ^ 2) * (r * (μ * e)) := by ring
  have q2 : Real.sqrt (∑ ip, g j ip ^ 2) * (Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) * (θ + α * V)) =
      Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) * (θ + α * V) := by ring
  linarith

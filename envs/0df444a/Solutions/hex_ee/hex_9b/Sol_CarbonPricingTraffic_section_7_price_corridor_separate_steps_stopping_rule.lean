-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_stopping_rule
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:03:09.398586+00:00
-- url     : https://prove2.me/submissions/7a895437-bfa5-4b29-927f-bfcc8235fc74

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_38.hex_56.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_noisy_stopping_rule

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
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ ε > 0,
      (∀ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤ (1 - Real.sqrt (1 - α * κ)) * ε →
        Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤ ε) ∧
      (∃ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤
        (1 - Real.sqrt (1 - α * κ)) * ε) := by
  intro ε hε
  have hq1 : Real.sqrt (1 - α * κ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    have : 0 < α * κ := mul_pos hα hκ0
    linarith
  have h1q : 0 < 1 - Real.sqrt (1 - α * κ) := by linarith
  have hV : ∀ k, Real.sqrt (∑ j, w j * ((fun k j => Inst.totalExt (Inst.constExt g) j (xs (lam k))) k j -
      Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ 0 := by
    intro k
    simp
  have hθ : (1 - Real.sqrt (1 - α * κ)) * ε > 2 * α * 0 / (1 - Real.sqrt (1 - α * κ)) := by
    rw [mul_zero, zero_div]
    exact mul_pos h1q hε
  have hstop := section_7_price_corridor_separate_steps_noisy_stopping_rule N τ μ hμ hsm g B w hw xs
    hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hκ0 hακ hαC lam h0
    (fun k j => Inst.totalExt (Inst.constExt g) j (xs (lam k))) hstep 0 hV _ hθ
  refine ⟨fun n hn => ?_, hstop.2⟩
  have h := hstop.1 n hn
  rw [mul_zero, add_zero] at h
  exact le_of_mul_le_mul_left h h1q

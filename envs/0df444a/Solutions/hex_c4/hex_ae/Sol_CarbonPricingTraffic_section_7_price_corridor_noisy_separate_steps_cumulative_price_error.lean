-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_cumulative_price_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:48:33.469433+00:00
-- url     : https://prove2.me/submissions/9be53d67-23e4-49fe-bada-2de7dd1c13dc

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_5b.hex_f2.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_time_varying_error_bound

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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j)))) :
    (∀ N : ℕ, (1 - Real.sqrt (1 - α * κ)) * ∑ n ∈ Finset.range N, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        α * ∑ k ∈ Finset.range N, Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) ∧
    (0 < κ → Summable (fun k => Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) →
      Summable (fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j))) := by
  obtain ⟨hone, -⟩ := section_7_price_corridor_noisy_separate_steps_time_varying_error_bound N τ μ hμ hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0 obs hstep
  set s : ℕ → ℝ := fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) with hs
  set e : ℕ → ℝ := fun k => Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) with he
  set q := Real.sqrt (1 - α * κ) with hqdef
  have hs0 : ∀ n, 0 ≤ s n := fun n => Real.sqrt_nonneg _
  have he0 : ∀ k, 0 ≤ e k := fun k => Real.sqrt_nonneg _
  have hcum : ∀ N : ℕ, (1 - q) * ∑ n ∈ Finset.range N, s n ≤ s 0 + α * ∑ k ∈ Finset.range N, e k := by
    intro N
    have h1 : ∑ n ∈ Finset.range N, s (n + 1) ≤
        q * ∑ n ∈ Finset.range N, s n + α * ∑ k ∈ Finset.range N, e k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun n _ => hone n
    have h2 : ∑ n ∈ Finset.range (N + 1), s n = ∑ n ∈ Finset.range N, s (n + 1) + s 0 :=
      Finset.sum_range_succ' _ _
    have h3 : ∑ n ∈ Finset.range (N + 1), s n = ∑ n ∈ Finset.range N, s n + s N :=
      Finset.sum_range_succ _ _
    have := hs0 N
    nlinarith
  refine ⟨hcum, fun hκ0 hsum => ?_⟩
  have hq1 : q < 1 := by
    rw [hqdef, Real.sqrt_lt' one_pos]
    nlinarith [mul_pos hα hκ0]
  have hq : 0 < 1 - q := by linarith
  refine summable_of_sum_range_le (c := (s 0 + α * ∑' k, e k) / (1 - q)) hs0 fun N => ?_
  rw [le_div_iff₀ hq, mul_comm]
  have h1 := hcum N
  have h2 : ∑ k ∈ Finset.range N, e k ≤ ∑' k, e k :=
    hsum.sum_le_tsum _ fun k _ => he0 k
  nlinarith

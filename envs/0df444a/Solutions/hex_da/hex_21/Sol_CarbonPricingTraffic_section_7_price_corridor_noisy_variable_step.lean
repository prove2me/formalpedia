-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_variable_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:34:16.861034+00:00
-- url     : https://prove2.me/submissions/08be42f1-b5dd-4a32-a0bd-7078692dd2f2

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_24.hex_41.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_price_corridor

namespace MNoisy

theorem sqrt_sum_add_le {J : Type} [Fintype J] (f h : J → ℝ) :
    Real.sqrt (∑ j, (f j + h j) ^ 2) ≤ Real.sqrt (∑ j, f j ^ 2) + Real.sqrt (∑ j, h j ^ 2) := by
  have hF : 0 ≤ ∑ j, f j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH : 0 ≤ ∑ j, h j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ j, f j * h j) ^ 2 ≤ (∑ j, f j ^ 2) * (∑ j, h j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hfh : ∑ j, f j * h j ≤ Real.sqrt (∑ j, f j ^ 2) * Real.sqrt (∑ j, h j ^ 2) := by
    rw [← Real.sqrt_mul hF]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ j, (f j + h j) ^ 2 = ∑ j, f j ^ 2 + 2 * ∑ j, f j * h j + ∑ j, h j ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Real.sqrt_le_left (by positivity)]
  rw [hexp]
  have h1 := Real.sq_sqrt hF
  have h2 := Real.sq_sqrt hH
  nlinarith

end MNoisy

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hαC : ∀ k, α k * ∑ j, ∑ ip, g j ip ^ 2 ≤ 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α k * (obs k j - B j)))) :
    ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2) ≤ Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) +
      ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) := by
  have hlohi : ∀ j, lo j ≤ hi j := fun j => (hlsb j).1.trans (hlsb j).2
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact (hlo j).trans (le_min (hlohi j) (le_max_left _ _))
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  set ν : ℕ → ℝ := fun k => Real.sqrt (∑ j, (obs k j - Gt j (xs (lam k))) ^ 2) with hν
  have hclamp : ∀ j (a b : ℝ), |min (hi j) (max (lo j) a) - min (hi j) (max (lo j) b)| ≤ |a - b| := by
    intro j a b
    have h1 := abs_max_sub_max_le_abs a b (lo j)
    rw [max_comm a, max_comm b] at h1
    have h2 := abs_min_sub_min_le_max (hi j) (max (lo j) a) (hi j) (max (lo j) b)
    rw [sub_self, abs_zero] at h2
    exact h2.trans (max_le (abs_nonneg _) h1)
  set nx : ℕ → J → ℝ := fun k j =>
    min (hi j) (max (lo j) (lam k j + α k * (Gt j (xs (lam k)) - B j))) with hnx
  have one : ∀ k, Real.sqrt (∑ j, (lam (k + 1) j - ls j) ^ 2) ≤
      Real.sqrt (∑ j, (lam k j - ls j) ^ 2) + α k * ν k := by
    intro k
    let lam' : ℕ → J → ℝ := fun n => Nat.rec (lam k)
      (fun _ l' j => min (hi j) (max (lo j)
        (l' j + α k * (Inst.totalExt (Inst.constExt g) j (xs l') - B j)))) n
    have hF := (section_7_multi_pollutant_trial_and_error_price_corridor N τ μ hμ hsm g B (α k) (hα k)
      xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown lam' (fun j => hnn k j) (fun n j => rfl)).1 0
    have hF' : ∑ j, (nx k j - ls j) ^ 2 ≤ ∑ j, (lam k j - ls j) ^ 2 := by
      have hc : 0 ≤ α k * (2 * μ - α k * ∑ j, ∑ ip, g j ip ^ 2) :=
        mul_nonneg (hα k).le (by linarith [hαC k])
      have hE : 0 ≤ ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 :=
        Finset.sum_nonneg fun ip _ => sq_nonneg _
      have := mul_nonneg hc hE
      have hF2 : ∑ j, (nx k j - ls j) ^ 2 ≤ ∑ j, (lam k j - ls j) ^ 2 -
          α k * (2 * μ - α k * ∑ j, ∑ ip, g j ip ^ 2) * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 := hF
      linarith
    have hsplit : ∑ j, (lam (k + 1) j - ls j) ^ 2 =
        ∑ j, ((nx k j - ls j) + (lam (k + 1) j - nx k j)) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    refine (MNoisy.sqrt_sum_add_le _ _).trans (add_le_add (Real.sqrt_le_sqrt hF') ?_)
    have hterm : ∀ j, (lam (k + 1) j - nx k j) ^ 2 ≤
        (α k * (obs k j - Gt j (xs (lam k)))) ^ 2 := by
      intro j
      rw [hstep k j]
      have h := hclamp j (lam k j + α k * (obs k j - B j))
        (lam k j + α k * (Gt j (xs (lam k)) - B j))
      have heq : lam k j + α k * (obs k j - B j) - (lam k j + α k * (Gt j (xs (lam k)) - B j)) =
          α k * (obs k j - Gt j (xs (lam k))) := by ring
      rw [heq] at h
      calc (min (hi j) (max (lo j) (lam k j + α k * (obs k j - B j))) - nx k j) ^ 2
          = |min (hi j) (max (lo j) (lam k j + α k * (obs k j - B j))) - nx k j| ^ 2 :=
            (sq_abs _).symm
        _ ≤ |α k * (obs k j - Gt j (xs (lam k)))| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = _ := sq_abs _
    calc Real.sqrt (∑ j, (lam (k + 1) j - nx k j) ^ 2)
        ≤ Real.sqrt (∑ j, (α k * (obs k j - Gt j (xs (lam k)))) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => hterm j)
      _ = α k * ν k := by
          simp only [hν, mul_pow, ← Finset.mul_sum]
          rw [Real.sqrt_mul (sq_nonneg (α k)), Real.sqrt_sq (hα k).le]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := one n
    simp only [hν, hGt] at this
    linarith

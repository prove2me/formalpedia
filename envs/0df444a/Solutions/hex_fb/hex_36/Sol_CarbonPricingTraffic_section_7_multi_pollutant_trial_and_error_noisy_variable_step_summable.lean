-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_variable_step_summable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:35:10.152182+00:00
-- url     : https://prove2.me/submissions/a8ed0dca-d545-468d-8593-62884e8e7dae

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_b6.hex_5f.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_variable_step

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
    (hαC : ∀ k, α k * ∑ j, ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α k * (obs k j - B j)))
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S) :
    ∀ n, μ * ∑ k ∈ Finset.range n, α k * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
      (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) + S) ^ 2 + 2 * S ^ 2 := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  set ν : ℕ → ℝ := fun k => Real.sqrt (∑ j, (obs k j - Gt j (xs (lam k))) ^ 2) with hν
  set a : ℕ → ℝ := fun k => α k * ν k with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k => mul_nonneg (hα k).le (Real.sqrt_nonneg _)
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 with hE
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun ip _ => sq_nonneg _
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 with hD
  have hD0 : ∀ k, 0 ≤ D k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS' : ∀ n, ∑ k ∈ Finset.range n, a k ≤ S := hS
  have hS0 : 0 ≤ S := by simpa using hS' 0
  have haS : ∀ k, a k ≤ S := by
    intro k
    have h := hS' (k + 1)
    have h2 := Finset.single_le_sum (fun i (_ : i ∈ Finset.range (k + 1)) => ha0 i)
      (Finset.self_mem_range_succ k)
    linarith
  set nx : ℕ → J → ℝ := fun k j => max 0 (lam k j + α k * (Gt j (xs (lam k)) - B j)) with hnx
  -- noiseless step: Fejér decrease
  have fej : ∀ k, ∑ j, (nx k j - ls j) ^ 2 ≤ D k - α k * μ * E k := by
    intro k
    let lam' : ℕ → J → ℝ := fun n => Nat.rec (lam k)
      (fun _ l' j => max 0 (l' j + α k * (Inst.totalExt (Inst.constExt g) j (xs l') - B j))) n
    exact (section_7_multi_pollutant_trial_and_error_variable_step N τ μ hμ hsm g B (fun _ => α k)
      (fun _ => hα k) (fun _ => hαC k) xs hxs ls hls xstar hxstar hB hcs lam' (fun j => hnn k j)
      (fun n j => rfl)).1 0
  -- noisy step
  have pert : ∀ k, Real.sqrt (D (k + 1)) ≤ Real.sqrt (∑ j, (nx k j - ls j) ^ 2) + a k := by
    intro k
    have hsplit : D (k + 1) = ∑ j, ((nx k j - ls j) + (lam (k + 1) j - nx k j)) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    refine (MNoisy.sqrt_sum_add_le _ _).trans (add_le_add_right ?_ _)
    have hterm : ∀ j, (lam (k + 1) j - nx k j) ^ 2 ≤
        (α k * (obs k j - Gt j (xs (lam k)))) ^ 2 := by
      intro j
      rw [hstep k j]
      have h := abs_max_sub_max_le_abs (lam k j + α k * (obs k j - B j))
        (lam k j + α k * (Gt j (xs (lam k)) - B j)) 0
      rw [max_comm (lam k j + α k * (obs k j - B j)),
        max_comm (lam k j + α k * (Gt j (xs (lam k)) - B j))] at h
      have heq : lam k j + α k * (obs k j - B j) - (lam k j + α k * (Gt j (xs (lam k)) - B j)) =
          α k * (obs k j - Gt j (xs (lam k))) := by ring
      rw [heq] at h
      calc (max 0 (lam k j + α k * (obs k j - B j)) - nx k j) ^ 2
          = |max 0 (lam k j + α k * (obs k j - B j)) - nx k j| ^ 2 := (sq_abs _).symm
        _ ≤ |α k * (obs k j - Gt j (xs (lam k)))| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = _ := sq_abs _
    calc Real.sqrt (∑ j, (lam (k + 1) j - nx k j) ^ 2)
        ≤ Real.sqrt (∑ j, (α k * (obs k j - Gt j (xs (lam k)))) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => hterm j)
      _ = a k := by
          simp only [ha, hν, mul_pow, ← Finset.mul_sum]
          rw [Real.sqrt_mul (sq_nonneg (α k)), Real.sqrt_sq (hα k).le]
  have hA : ∀ k, Real.sqrt (∑ j, (nx k j - ls j) ^ 2) ≤ Real.sqrt (D k) := fun k =>
    Real.sqrt_le_sqrt (by linarith [fej k, mul_nonneg (mul_nonneg (hα k).le hμ.le) (hE0 k)])
  set r := Real.sqrt (D 0) with hr
  have hbound : ∀ n, Real.sqrt (D n) ≤ r + ∑ k ∈ Finset.range n, a k := by
    intro n
    induction n with
    | zero => simp [hr]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [pert n, hA n]
  have hR : ∀ n, Real.sqrt (D n) ≤ r + S := fun n => (hbound n).trans (by linarith [hS' n])
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  -- squared one-step inequality
  have sq1 : ∀ k, D (k + 1) ≤ D k - α k * μ * E k + (2 * (r + S) + S) * a k := by
    intro k
    have hA0 : 0 ≤ ∑ j, (nx k j - ls j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    set s := Real.sqrt (∑ j, (nx k j - ls j) ^ 2) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = ∑ j, (nx k j - ls j) ^ 2 := Real.sq_sqrt hA0
    have hsR : s ≤ r + S := (hA k).trans (hR k)
    have hDk : Real.sqrt (D (k + 1)) ^ 2 = D (k + 1) := Real.sq_sqrt (hD0 _)
    have hDs0 := Real.sqrt_nonneg (D (k + 1))
    have hp := pert k
    have h1 : D (k + 1) ≤ (s + a k) ^ 2 := by
      rw [← hDk]; exact pow_le_pow_left₀ hDs0 hp 2
    have h2 : (s + a k) ^ 2 ≤ s ^ 2 + 2 * (r + S) * a k + S * a k := by
      have e1 : 2 * s * a k ≤ 2 * (r + S) * a k := by
        have := mul_le_mul_of_nonneg_right hsR (ha0 k); linarith
      have e2 : a k * a k ≤ S * a k := mul_le_mul_of_nonneg_right (haS k) (ha0 k)
      nlinarith
    have := fej k
    nlinarith
  intro n
  have hsum : D n ≤ D 0 - μ * ∑ k ∈ Finset.range n, α k * E k +
      (2 * (r + S) + S) * ∑ k ∈ Finset.range n, a k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have := sq1 n
      nlinarith
  have hD0r : D 0 = r ^ 2 := (Real.sq_sqrt (hD0 0)).symm
  have hc : (2 * (r + S) + S) * ∑ k ∈ Finset.range n, a k ≤ (2 * (r + S) + S) * S :=
    mul_le_mul_of_nonneg_left (hS' n) (by linarith)
  have := hD0 n
  show μ * ∑ k ∈ Finset.range n, α k * E k ≤ (r + S) ^ 2 + 2 * S ^ 2
  nlinarith

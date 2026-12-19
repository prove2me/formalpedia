-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_variable_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:30:21.73338+00:00
-- url     : https://prove2.me/submissions/323996e4-dbd5-4dc1-a4c6-638bd612d9d0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_95.hex_9c.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hαC : ∀ k, α k * ∑ j, ∑ ip, g j ip ^ 2 ≤ 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α k * (obs k j - B j))) :
    ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2) ≤ Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) +
      ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  -- one noisy step, via the constant-step result restarted at `lam k`
  have one : ∀ k, Real.sqrt (∑ j, (lam (k + 1) j - ls j) ^ 2) ≤
      Real.sqrt (∑ j, (lam k j - ls j) ^ 2) +
        α k * Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) := by
    intro k
    let o : ℕ → (J → ℝ) → J → ℝ := fun n l j =>
      if n = 0 then obs k j else Inst.totalExt (Inst.constExt g) j (xs l)
    let lam' : ℕ → J → ℝ := fun n => Nat.rec (lam k)
      (fun m l j => max 0 (l j + α k * (o m l j - B j))) n
    let obs' : ℕ → J → ℝ := fun n => o n (lam' n)
    have hstep' : ∀ n j, lam' (n + 1) j = max 0 (lam' n j + α k * (obs' n j - B j)) :=
      fun n j => rfl
    have hz : ∀ n, n ≠ 0 → Real.sqrt (∑ j, (obs' n j -
        Inst.totalExt (Inst.constExt g) j (xs (lam' n))) ^ 2) = 0 := by
      intro n hn
      simp [obs', o, hn]
    have hnoise : Summable fun n => Real.sqrt (∑ j, (obs' n j -
        Inst.totalExt (Inst.constExt g) j (xs (lam' n))) ^ 2) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn => hz n (by simpa using hn)
    have h := (section_7_multi_pollutant_trial_and_error_noisy N τ μ hμ hsm g B (α k) (hα k) xs hxs
      ls hls xstar hxstar hB hcs lam' (fun j => hnn k j) obs' hstep' hnoise).1 (hαC k) 1
    have hl1 : lam' 1 = lam (k + 1) := by
      funext j
      show max 0 (lam k j + α k * (obs k j - B j)) = lam (k + 1) j
      rw [hstep k j]
    have hl0 : lam' 0 = lam k := rfl
    have ho0 : obs' 0 = obs k := by funext j; simp [obs', o]
    rw [hl1] at h
    simpa [hl0, ho0] using h
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := one n
    linarith

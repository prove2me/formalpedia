-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_variable_scale
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:09:11.301948+00:00
-- url     : https://prove2.me/submissions/4ba9381c-2c96-488d-8243-ec0088c770b0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_0e.hex_5f.Thm_CarbonPricingTraffic_section_7_price_corridor_trial_and_error_separate_steps

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hηC : ∀ k, η k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + η k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    (∀ k, ∑ j, (lam (k + 1) j - ls j) ^ 2 / w j ≤ ∑ j, (lam k j - ls j) ^ 2 / w j -
      η k * μ * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) ∧
    (∀ n, μ * ∑ k ∈ Finset.range n, η k * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
      ∑ j, (lam 0 j - ls j) ^ 2 / w j) := by
  have hlohi : ∀ j, lo j ≤ hi j := fun j => (hlsb j).1.trans (hlsb j).2
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact (hlo j).trans (le_min (hlohi j) (le_max_left _ _))
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 with hE
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 / w j with hD
  have hD0 : ∀ k, 0 ≤ D k := fun k =>
    Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  -- rescaling identity for the weighted norm
  have hscale : ∀ (k : ℕ) (f : J → ℝ),
      η k * ∑ j, f j / (η k * w j) = ∑ j, f j / w j := by
    intro k f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hη k).ne'
    have := (hw j).ne'
    field_simp
  have one : ∀ k, D (k + 1) ≤ D k - η k * μ * E k := by
    intro k
    let lam' : ℕ → J → ℝ := fun n => Nat.rec (lam k)
      (fun _ l' j => min (hi j) (max (lo j) (l' j + η k * w j *
        (Inst.totalExt (Inst.constExt g) j (xs l') - B j)))) n
    have h := (section_7_price_corridor_trial_and_error_separate_steps N τ μ hμ hsm g B
      (fun j => η k * w j) (fun j => mul_pos (hη k) (hw j)) xs hxs ls xstar hxstar lo hi hlo hlsb
      hup hdown lam' (fun j => hnn k j) (fun n j => rfl)).1 0
    have hl1 : lam' 1 = lam (k + 1) := by
      funext j
      show min (hi j) (max (lo j)
        (lam k j + η k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) =
        lam (k + 1) j
      rw [hstep k j]
    have hl0 : lam' 0 = lam k := rfl
    simp only [zero_add] at h
    rw [hl1, hl0] at h
    have hC : ∑ j, η k * w j * ∑ ip, g j ip ^ 2 = η k * ∑ j, w j * ∑ ip, g j ip ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hC] at h
    have h2 := mul_le_mul_of_nonneg_left h (hη k).le
    rw [mul_sub, hscale k, hscale k] at h2
    have h3 : η k * μ * E k ≤
        η k * ((2 * μ - η k * ∑ j, w j * ∑ ip, g j ip ^ 2) * E k) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hE0 k)
      apply mul_le_mul_of_nonneg_left _ (hη k).le
      linarith [hηC k]
    change D (k + 1) ≤ D k - η k * ((2 * μ - η k * ∑ j, w j * ∑ ip, g j ip ^ 2) * E k) at h2
    linarith
  refine ⟨one, fun n => ?_⟩
  have hsum : ∀ n, D n + μ * ∑ k ∈ Finset.range n, η k * E k ≤ D 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have := one n
      linarith
  have := hsum n
  have := hD0 n
  linarith

-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_scale
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:16:50.723816+00:00
-- url     : https://prove2.me/submissions/4fba85ff-f6fe-4b0d-ad7b-a9fd0d299db4

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_9b.hex_f9.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps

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
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hηC : ∀ k, η k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + η k * w j * (obs k j - B j))) :
    ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
      ∑ k ∈ Finset.range n, η k *
        Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  have hsqd : ∀ j (a : ℝ), (a / Real.sqrt (w j)) ^ 2 = a ^ 2 / w j := fun j a => by
    rw [div_pow, Real.sq_sqrt (hw j).le]
  have hscale : ∀ (k : ℕ) (f : J → ℝ),
      η k * ∑ j, f j / (η k * w j) = ∑ j, f j / w j := by
    intro k f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hη k).ne'
    have := (hw j).ne'
    field_simp
  set nx : ℕ → J → ℝ := fun k j => max 0 (lam k j + η k * w j * (Gt j (xs (lam k)) - B j)) with hnx
  have one : ∀ k, Real.sqrt (∑ j, (lam (k + 1) j - ls j) ^ 2 / w j) ≤
      Real.sqrt (∑ j, (lam k j - ls j) ^ 2 / w j) +
      η k * Real.sqrt (∑ j, w j * (obs k j - Gt j (xs (lam k))) ^ 2) := by
    intro k
    -- noiseless step
    let lam' : ℕ → J → ℝ := fun n => Nat.rec (lam k)
      (fun _ l' j => max 0 (l' j + η k * w j *
        (Inst.totalExt (Inst.constExt g) j (xs l') - B j))) n
    have h := (section_7_multi_pollutant_trial_and_error_separate_steps N τ μ hμ hsm g B
      (fun j => η k * w j) (fun j => mul_pos (hη k) (hw j)) xs hxs ls hls xstar hxstar hB hcs
      lam' (fun j => hnn k j) (fun n j => rfl)).1 0
    simp only [zero_add] at h
    have hl1 : lam' 1 = nx k := rfl
    have hl0 : lam' 0 = lam k := rfl
    rw [hl1, hl0] at h
    have hC : ∑ j, η k * w j * ∑ ip, g j ip ^ 2 = η k * ∑ j, w j * ∑ ip, g j ip ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hC] at h
    have hE0 : 0 ≤ ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hc0 : 0 ≤ (2 * μ - η k * ∑ j, w j * ∑ ip, g j ip ^ 2) := by linarith [hηC k]
    have h1 : ∑ j, (nx k j - ls j) ^ 2 / (η k * w j) ≤
        ∑ j, (lam k j - ls j) ^ 2 / (η k * w j) := by
      have := mul_nonneg hc0 hE0
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (hη k).le
    rw [hscale k, hscale k] at h2
    -- perturbation
    have hsplit : ∑ j, (lam (k + 1) j - ls j) ^ 2 / w j =
        ∑ j, ((nx k j - ls j) / Real.sqrt (w j) +
          (lam (k + 1) j - nx k j) / Real.sqrt (w j)) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_div, hsqd]
      ring_nf
    rw [hsplit]
    refine (MNoisy.sqrt_sum_add_le _ _).trans (add_le_add ?_ ?_)
    · simp only [hsqd]
      exact Real.sqrt_le_sqrt h2
    · have hterm : ∀ j, ((lam (k + 1) j - nx k j) / Real.sqrt (w j)) ^ 2 ≤
          η k ^ 2 * (w j * (obs k j - Gt j (xs (lam k))) ^ 2) := by
        intro j
        rw [hsqd, hstep k j]
        have h := abs_max_sub_max_le_abs (lam k j + η k * w j * (obs k j - B j))
          (lam k j + η k * w j * (Gt j (xs (lam k)) - B j)) 0
        rw [max_comm (lam k j + η k * w j * (obs k j - B j)),
          max_comm (lam k j + η k * w j * (Gt j (xs (lam k)) - B j))] at h
        have heq : lam k j + η k * w j * (obs k j - B j) -
            (lam k j + η k * w j * (Gt j (xs (lam k)) - B j)) =
            η k * w j * (obs k j - Gt j (xs (lam k))) := by ring
        rw [heq] at h
        have hsq : (max 0 (lam k j + η k * w j * (obs k j - B j)) - nx k j) ^ 2 ≤
            (η k * w j * (obs k j - Gt j (xs (lam k)))) ^ 2 := by
          rw [← sq_abs, ← sq_abs (η k * w j * _)]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [div_le_iff₀ (hw j)]
        calc (max 0 (lam k j + η k * w j * (obs k j - B j)) - nx k j) ^ 2
            ≤ (η k * w j * (obs k j - Gt j (xs (lam k)))) ^ 2 := hsq
          _ = η k ^ 2 * (w j * (obs k j - Gt j (xs (lam k))) ^ 2) * w j := by ring
      calc Real.sqrt (∑ j, ((lam (k + 1) j - nx k j) / Real.sqrt (w j)) ^ 2)
          ≤ Real.sqrt (∑ j, η k ^ 2 * (w j * (obs k j - Gt j (xs (lam k))) ^ 2)) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => hterm j)
        _ = η k * Real.sqrt (∑ j, w j * (obs k j - Gt j (xs (lam k))) ^ 2) := by
            rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hη k).le]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := one n
    simp only [hGt] at this
    linarith

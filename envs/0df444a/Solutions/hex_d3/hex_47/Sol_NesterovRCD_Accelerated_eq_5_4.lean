-- Prove2me | solution 1 for NesterovRCD.Accelerated.eq_5_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:58.811139+00:00
-- url     : https://prove2.me/submissions/120616c3-522f-4052-9a35-5ef0c1cdd077

import Mathlib
import Definitions.hex_9b.hex_33.Def_NesterovRCD_HighProb_Basic
import Definitions.hex_78.hex_83.Def_NesterovRCD_Accelerated_ACDM

open NesterovRCD.Accelerated

private lemma largerRoot (c r : ℝ) (hr : 0 ≤ r) :
    let g := (c + Real.sqrt (c ^ 2 + 4 * r)) / 2
    0 ≤ g ∧ g ^ 2 = c * g + r := by
  have h : c ^ 2 ≤ c ^ 2 + 4 * r := le_add_of_nonneg_right (by positivity)
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs] at hs
  dsimp only
  constructor
  · linarith only [neg_le_abs c, hs]
  · linear_combination Real.sq_sqrt ((sq_nonneg c).trans h) / 4

private lemma betaPos (n σ g r : ℝ) (hn : 0 < n) (hσ0 : 0 ≤ σ)
    (hσn : σ < n ^ 2) (hr : 0 ≤ r)
    (hq : g ^ 2 - g / n = (1 - g * σ / n) * r) : 0 < 1 - g * σ / n := by
  by_contra! h
  have hlarge : n ≤ g * σ := (one_le_div hn).mp (sub_nonpos.mp h)
  have hg := pos_of_mul_pos_left (hn.trans_le hlarge) hσ0
  have hsmall : g ^ 2 ≤ g / n :=
    sub_nonpos.mp (hq.trans_le (mul_nonpos_of_nonpos_of_nonneg h hr))
  have hgn : g * n ≤ 1 := by
    apply le_of_mul_le_mul_left _ hg
    rw [mul_one, ← mul_assoc, ← sq]
    exact (le_div_iff₀ hn).mp hsmall
  linarith only [hlarge, mul_lt_mul_of_pos_left hσn hg, mul_le_mul_of_nonneg_right hgn hn.le]

private lemma acdmStep (n : ℕ) (hn : 0 < n) (σ : ℝ) (hσ0 : 0 ≤ σ)
    (hσn : σ < (n : ℝ) ^ 2) (a b : ℝ) (hb : 0 < b) :
    let g := gammaOf n σ a b
    let b' := b / Real.sqrt (1 - g * σ / n)
    let a' := g * b'
    0 < b' ∧
      (σ / n * a' * b' ≤ b' ^ 2 - b ^ 2 ∧
       b' ^ 2 - b ^ 2 ≤ 2 * b' * (b' - b) ∧
       b + σ / (2 * n) * a ≤ b') := by
  intro g b' a'
  let β := 1 - g * σ / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 ≤ a ^ 2 / b ^ 2 := by positivity
  obtain ⟨hg, hroot⟩ : 0 ≤ g ∧ g ^ 2 = (1 - σ * a ^ 2 / b ^ 2) / n * g + a ^ 2 / b ^ 2 :=
    largerRoot _ _ hr
  have hq : g ^ 2 - g / n = β * (a ^ 2 / b ^ 2) := by
    rw [hroot]
    dsimp only [β]
    ring
  have hβ : 0 < β := betaPos n σ g _ hn' hσ0 hσn hr hq
  have hb' : 0 < b' := div_pos hb (Real.sqrt_pos.2 hβ)
  have hbsq : β * b' ^ 2 = b ^ 2 := by
    change β * (b / Real.sqrt β) ^ 2 = _
    rw [div_pow, Real.sq_sqrt hβ.le, mul_div_cancel₀ _ hβ.ne']
  have ha : a ≤ a' := by
    apply le_of_sq_le_sq _ (mul_nonneg hg hb'.le)
    calc
      a ^ 2 = β * (a ^ 2 / b ^ 2) * b' ^ 2 := by
        rw [mul_right_comm, hbsq, mul_div_cancel₀ _ (pow_ne_zero 2 hb.ne')]
      _ ≤ g ^ 2 * b' ^ 2 := by
        rw [← hq]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ (div_nonneg hg hn'.le)) (sq_nonneg _)
      _ = a' ^ 2 := (mul_pow g b' 2).symm
  have heq : σ / n * a' * b' = b' ^ 2 - b ^ 2 := by
    dsimp only [β] at hbsq
    dsimp only [a']
    linear_combination -hbsq
  have hu : b' ^ 2 - b ^ 2 ≤ 2 * b' * (b' - b) := by
    linarith only [sq_nonneg (b' - b)]
  refine ⟨hb', heq.le, hu, ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 2 * b' by positivity)
  calc
    2 * b' * (b + σ / (2 * n) * a) = 2 * b' * b + σ / n * a * b' := by ring
    _ ≤ 2 * b' * b + σ / n * a' * b' := by
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha (div_nonneg hσ0 hn'.le)) hb'.le) _
    _ ≤ 2 * b' * b' := by linarith only [heq, hu]

theorem solution (n : ℕ) (hn : 0 < n) (σ : ℝ) (hσ0 : 0 ≤ σ) (hσn : σ < (n : ℝ) ^ 2) (k : ℕ) :
    σ / n * acdmA n σ (k + 1) * acdmB n σ (k + 1) ≤ acdmB n σ (k + 1) ^ 2 - acdmB n σ k ^ 2 ∧
    acdmB n σ (k + 1) ^ 2 - acdmB n σ k ^ 2
      ≤ 2 * acdmB n σ (k + 1) * (acdmB n σ (k + 1) - acdmB n σ k) ∧
    acdmB n σ k + σ / (2 * n) * acdmA n σ k ≤ acdmB n σ (k + 1) := by
  have hb : 0 < acdmB n σ k := by
    induction k with
    | zero => change (0 : ℝ) < 2; norm_num
    | succ j ih => exact (acdmStep n hn σ hσ0 hσn (acdmA n σ j) _ ih).1
  exact (acdmStep n hn σ hσ0 hσn (acdmA n σ k) _ hb).2

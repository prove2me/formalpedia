-- Prove2me | solution 1 for FoundationsML.MultiClass.quadratic_loss_not_realizable_linear_consistent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:14:50.115065+00:00
-- url     : https://prove2.me/submissions/a32819f7-0be4-4371-8f58-1e40375d5010

import Mathlib

open Finset

lemma lsq_key (r d1 d2 d3 d4 : ℝ) (hr1 : r < 1)
    (h : d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2 ≤ 1/250) :
    0 < 2/5 - r/5 + (d3 + d4 - d1 - d2) := by
  nlinarith [sq_nonneg (d3 - d4), sq_nonneg (d3 + d1), sq_nonneg (d3 + d2),
    sq_nonneg (d4 + d1), sq_nonneg (d4 + d2), sq_nonneg (d1 - d2),
    sq_nonneg (d3 + d4 - d1 - d2 + 1/5)]

theorem solution :
    let r : ℝ := Real.sqrt 2 / 2
    let c : Fin 8 → ℝ := ![r, 0, -r, -1, -r, 0, r, 1]
    let s : Fin 8 → ℝ := ![r, 1, r, 0, -r, -1, -r, 0]
    let p : Fin 8 → ℝ := ![1/20, 1/5, 1/20, 1/5, 1/20, 1/5, 1/20, 1/5]
    let score : (Fin 8 → ℝ) → (Fin 8 → ℝ) → Fin 8 → Fin 8 → ℝ := fun a b z j =>
      a z * c j + b z * s j
    let Ψ : (Fin 8 → ℝ) → (Fin 8 → ℝ) → ℝ := fun a b =>
      ∑ j, p j * (-(score a b j j) + (1/2) * ∑ z, (score a b z j) ^ 2)
    let aS : Fin 8 → ℝ := fun z => 2 * p z * c z
    let bS : Fin 8 → ℝ := fun z => 2 * p z * s z
    -- (I) the source is realizable by the linear scores v_z = w_z
    (∀ j z, z ≠ j → score c s z j < score c s j j) ∧
    (∑ j, p j = 1) ∧ (∀ j, 0 ≤ p j) ∧
    -- (II) the unique minimizer of the expected L_Q loss over linear scores
    (∀ a b, Ψ a b = Ψ aS bS + (1/4) * ∑ z, ((a z - aS z) ^ 2 + (b z - bS z) ^ 2)) ∧
    -- every 1/1000-minimizer misclassifies all four light points
    (∀ a b, Ψ a b ≤ Ψ aS bS + 1/1000 →
      ∀ j ∈ ({0, 2, 4, 6} : Finset (Fin 8)), score a b j j < score a b (j + 1) j) ∧
    (∑ j ∈ ({0, 2, 4, 6} : Finset (Fin 8)), p j = 1/5) := by
  intro r c s p score Ψ aS bS
  have hr2 : r ^ 2 = 1/2 := by
    simp only [r]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hrpos : 0 < r := by simp only [r]; positivity
  have hr7 : 7/10 < r := by nlinarith
  have hr1 : r < 1 := by nlinarith
  -- second moment identity
  have hmom : ∀ x y : ℝ, ∑ j, p j * (x * c j + y * s j) ^ 2 = (x ^ 2 + y ^ 2) / 2 := by
    intro x y
    simp only [Fin.sum_univ_eight, p, c, s]
    simp
    linear_combination ((x ^ 2 + y ^ 2) / 5) * hr2
  have hΨ : ∀ a b, Ψ a b = ∑ z, (-(p z * (a z * c z + b z * s z)) + (a z ^ 2 + b z ^ 2) / 4) := by
    intro a b
    simp only [Ψ, score, mul_add, mul_neg, sum_add_distrib]
    congr 1
    have hx : ∀ x, p x * (1/2 * ∑ z, (a z * c x + b z * s x) ^ 2) =
        ∑ z, (1/2) * (p x * (a z * c x + b z * s x) ^ 2) := by
      intro x; rw [mul_sum, mul_sum]; exact sum_congr rfl fun z _ => by ring
    rw [sum_congr rfl fun x _ => hx x, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum, hmom]; ring
  have hid : ∀ a b, Ψ a b = Ψ aS bS + (1/4) * ∑ z, ((a z - aS z) ^ 2 + (b z - bS z) ^ 2) := by
    intro a b
    rw [hΨ a b, hΨ aS bS, Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    simp only [aS, bS]; ring
  refine ⟨fun j z hzj => ?_, by simp [p, Fin.sum_univ_eight]; norm_num,
    fun j => by fin_cases j <;> simp [p], hid, fun a b hab j hj => ?_,
    by simp [p]; norm_num⟩
  · simp only [score]
    fin_cases j <;> fin_cases z <;> simp [c, s] at hzj ⊢ <;> nlinarith
  · -- deviation bound
    have hdev : ∑ z, ((a z - aS z) ^ 2 + (b z - bS z) ^ 2) ≤ 4/1000 := by
      have := hid a b; linarith
    have hterm : ∀ z, (a z - aS z) ^ 2 + (b z - bS z) ^ 2 ≤ 4/1000 := fun z =>
      le_trans (single_le_sum (f := fun z => (a z - aS z) ^ 2 + (b z - bS z) ^ 2)
        (fun z _ => by positivity) (mem_univ z)) hdev
    have hpair : ∀ z w, z ≠ w → (a z - aS z) ^ 2 + (b z - bS z) ^ 2 +
        ((a w - aS w) ^ 2 + (b w - bS w) ^ 2) ≤ 4/1000 := by
      intro z w hzw
      have := sum_le_sum_of_subset_of_nonneg (f := fun z => (a z - aS z) ^ 2 + (b z - bS z) ^ 2)
        (subset_univ {z, w}) (fun z _ _ => by positivity)
      rw [sum_pair hzw] at this
      linarith
    simp only [mem_insert, mem_singleton] at hj
    simp only [score]
    rcases hj with rfl | rfl | rfl | rfl
    · have hp := hpair 0 1 (by decide)
      simp [aS, bS, c, s, p] at hp ⊢
      have hk := lsq_key r (a 0 - r/10) (b 0 - r/10) (a 1) (b 1 - 2/5) hr1 (by linarith)
      nlinarith [mul_pos hrpos hk]
    · have hp := hpair 2 3 (by decide)
      simp [aS, bS, c, s, p] at hp ⊢
      have hk := lsq_key r (-(a 2 + r/10)) (b 2 - r/10) (-(a 3 + 2/5)) (b 3) hr1 (by linarith)
      nlinarith [mul_pos hrpos hk]
    · have hp := hpair 4 5 (by decide)
      simp [aS, bS, c, s, p] at hp ⊢
      have hk := lsq_key r (-(a 4 + r/10)) (-(b 4 + r/10)) (-(a 5)) (-(b 5 + 2/5)) hr1
        (by linarith)
      nlinarith [mul_pos hrpos hk]
    · have hp := hpair 6 7 (by decide)
      simp [aS, bS, c, s, p] at hp ⊢
      have hk := lsq_key r (a 6 - r/10) (-(b 6 + r/10)) (a 7 - 2/5) (-(b 7)) hr1 (by linarith)
      nlinarith [mul_pos hrpos hk]

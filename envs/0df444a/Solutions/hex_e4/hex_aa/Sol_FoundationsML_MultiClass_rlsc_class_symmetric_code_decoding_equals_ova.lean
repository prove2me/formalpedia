-- Prove2me | solution 1 for FoundationsML.MultiClass.rlsc_class_symmetric_code_decoding_equals_ova
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:43:17.194131+00:00
-- url     : https://prove2.me/submissions/46421fe3-cb49-42a9-8917-0c145eb96bc6

import Mathlib

open Finset

theorem solution :
    -- (a) RLSC is linear in the labels: solutions for the class indicator right-hand sides combine
    (∀ {ℓ N : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) (c y : Fin N → Fin ℓ → ℝ) (m : Fin N → ℝ),
      (∀ i, A.mulVec (c i) = y i) → A.mulVec (∑ i, m i • c i) = ∑ i, m i • y i) ∧
    -- (b) square-loss decoding with a class-symmetric code without zero entries ranks classes as
    -- one-vs-all
    (∀ {N F : ℕ} (M : Fin N → Fin F → ℝ) (κ : ℝ) (f : Fin N → ℝ),
      (∀ r i, M r i = 1 ∨ M r i = -1) →
      (∀ r j, r ≠ j → M r ≠ M j) →
      (∀ r j, r ≠ j → ∑ i, M r i * M j i = κ) →
      ∀ r r', ∑ i, (1 - M r i * ∑ j, M j i * f j) ^ 2 ≤ ∑ i, (1 - M r' i * ∑ j, M j i * f j) ^ 2 ↔
        f r' ≤ f r) := by
  refine ⟨fun A c y m h => ?_, fun {N F} M κ f hpm hdist hsym r r' => ?_⟩
  · rw [Matrix.mulVec_sum]
    exact sum_congr rfl fun i _ => by rw [Matrix.mulVec_smul, h i]
  · have hsq : ∀ r i, M r i * M r i = 1 := fun r i => by
      rcases hpm r i with h | h <;> rw [h] <;> norm_num
    set h : Fin F → ℝ := fun i => ∑ j, M j i * f j with hh
    -- `∑_i M_ri h_i = (F - κ) f_r + κ ∑_j f_j`
    have hcross : ∀ r, ∑ i, M r i * h i = ((F : ℝ) - κ) * f r + κ * ∑ j, f j := by
      intro r
      simp only [hh, mul_sum]
      rw [sum_comm]
      have : ∀ j, ∑ i, M r i * (M j i * f j) = (if j = r then (F : ℝ) else κ) * f j := by
        intro j
        simp only [← mul_assoc]
        rw [← sum_mul]
        by_cases hj : j = r
        · subst hj; rw [if_pos rfl]
          rw [sum_congr rfl fun i _ => hsq j i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one]
        · rw [if_neg hj, hsym r j (Ne.symm hj)]
      rw [sum_congr rfl fun j _ => this j]
      rw [← add_sum_erase _ _ (mem_univ r), ← add_sum_erase _ (fun i => κ * f i) (mem_univ r),
        if_pos rfl]
      rw [sum_congr rfl fun j hj => by rw [if_neg (ne_of_mem_erase hj)]]
      ring
    have hloss : ∀ r, ∑ i, (1 - M r i * h i) ^ 2 =
        (F + ∑ i, h i ^ 2 - 2 * κ * ∑ j, f j) - 2 * ((F : ℝ) - κ) * f r := by
      intro r
      have : ∀ i, (1 - M r i * h i) ^ 2 = 1 - 2 * (M r i * h i) + h i ^ 2 := by
        intro i
        have := hsq r i
        have e : (M r i * h i) ^ 2 = (M r i * M r i) * h i ^ 2 := by ring
        rw [sub_sq, e, this]; ring
      rw [sum_congr rfl fun i _ => this i, sum_add_distrib, sum_sub_distrib, ← mul_sum, hcross]
      simp; ring
    show ∑ i, (1 - M r i * h i) ^ 2 ≤ ∑ i, (1 - M r' i * h i) ^ 2 ↔ f r' ≤ f r
    rw [hloss, hloss]
    by_cases hrr : r = r'
    · subst hrr; simp
    -- distinct rows force `κ < F`
    have hκ : κ < F := by
      have hne := hdist r r' hrr
      obtain ⟨i0, hi0⟩ : ∃ i, M r i ≠ M r' i := by
        by_contra hc; push Not at hc; exact hne (funext hc)
      have hsum : ∑ i, (M r i - M r' i) ^ 2 = 2 * F - 2 * κ := by
        have : ∀ i, (M r i - M r' i) ^ 2 = 2 - 2 * (M r i * M r' i) := by
          intro i; have := hsq r i; have := hsq r' i; nlinarith
        rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, ← mul_sum, hsym r r' hrr]; simp; ring
      have hpos : 0 < ∑ i, (M r i - M r' i) ^ 2 :=
        sum_pos' (fun i _ => sq_nonneg _) ⟨i0, mem_univ _, by
          have : M r i0 - M r' i0 ≠ 0 := sub_ne_zero.2 hi0
          positivity⟩
      linarith
    constructor
    · intro hle; nlinarith
    · intro hle; nlinarith

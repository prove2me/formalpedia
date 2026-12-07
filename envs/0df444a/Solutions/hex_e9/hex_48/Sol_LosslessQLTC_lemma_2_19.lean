-- Prove2me | solution 1 for LosslessQLTC.lemma_2_19
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:19:20.237511+00:00
-- url     : https://prove2.me/submissions/5c3a45cb-b5cb-43c9-80a9-929579fc1bc1

import Mathlib
import Definitions.hex_e1.hex_8f.Def_LosslessQLTC_Bigraph

open LosslessQLTC

lemma lqltc219_edge_left {L R : Type} (E : L → R → Prop) [DecidableRel E] (A : Finset L)
    (B : Finset R) : ∑ y ∈ B, degLeft E A y = edgeCount E A B := by
  simp only [degLeft, edgeCount, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_comm

lemma lqltc219_edge_right {L R : Type} (E : L → R → Prop) [DecidableRel E] (A : Finset L)
    (B : Finset R) : ∑ x ∈ A, degRight E B x = edgeCount E A B := by
  simp only [degRight, edgeCount, Finset.card_filter, Finset.sum_product]

lemma lqltc219_sum_deg {L R : Type} [Fintype L] [Fintype R] (E : L → R → Prop) [DecidableRel E]
    (D D' : ℕ) (hbi : IsBiregular E D D') (A : Finset L) :
    ∑ y : R, degLeft E A y = D * A.card := by
  rw [lqltc219_edge_left, ← lqltc219_edge_right]
  simp [hbi.1, mul_comm]

lemma lqltc219_part1 {L R : Type} [Fintype L] [Fintype R] [DecidableEq R]
    (E : L → R → Prop) [DecidableRel E] (D D' : ℕ) (hbi : IsBiregular E D D') (A : Finset L) :
    (∑ y : R, max ((degLeft E A y : ℝ) - 1) 0) = (D : ℝ) * A.card - (nbhd E A).card := by
  have key : ∀ y : R, max ((degLeft E A y : ℝ) - 1) 0 =
      (degLeft E A y : ℝ) - (if y ∈ nbhd E A then 1 else 0) := by
    intro y
    have hmem : y ∈ nbhd E A ↔ 0 < degLeft E A y := by
      simp [nbhd, degLeft, Finset.card_pos, Finset.Nonempty]
    by_cases h : y ∈ nbhd E A
    · have := hmem.1 h
      have : (1 : ℝ) ≤ degLeft E A y := by exact_mod_cast this
      rw [if_pos h, max_eq_left (by linarith)]
    · have : degLeft E A y = 0 := by have := mt hmem.2 h; omega
      rw [if_neg h, this]; norm_num
  simp_rw [key]
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, lqltc219_sum_deg E D D' hbi A]
  simp

theorem solution {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : L → R → Prop) [DecidableRel E] (D D' : ℕ) (c ε : ℝ)
    (hbi : IsBiregular E D D') (hl : IsOneSidedLossless E D c ε) :
    (∀ A : Finset L, (A.card : ℝ) ≤ c * Fintype.card L →
      (∑ y : R, max ((degLeft E A y : ℝ) - 1) 0) = (D : ℝ) * A.card - (nbhd E A).card ∧
      (D : ℝ) * A.card - (nbhd E A).card ≤ ε * D * A.card) ∧
    (∀ A : Finset L, (A.card : ℝ) ≤ c * Fintype.card L → ∀ B : Finset R,
      (edgeCount E A B : ℝ) ≤ B.card + ε * D * A.card) ∧
    (∀ B : Finset R,
      (((Finset.univ : Finset L).filter fun x => ε * D < (degRight E B x : ℝ)).card : ℝ) ≤
          c * Fintype.card L →
        (∑ x : L, max ((degRight E B x : ℝ) / D - ε) 0) ≤ (B.card : ℝ) / D) := by
  obtain ⟨-, -, hε0, -, hloss⟩ := hl
  have P1 : ∀ A : Finset L, (A.card : ℝ) ≤ c * Fintype.card L →
      (D : ℝ) * A.card - (nbhd E A).card ≤ ε * D * A.card := by
    intro A hA
    have := hloss A hA
    linarith
  have P2 : ∀ A : Finset L, (A.card : ℝ) ≤ c * Fintype.card L → ∀ B : Finset R,
      (edgeCount E A B : ℝ) ≤ B.card + ε * D * A.card := by
    intro A hA B
    rw [← lqltc219_edge_left, Nat.cast_sum]
    have h1 : ∀ y ∈ B, (degLeft E A y : ℝ) ≤ 1 + max ((degLeft E A y : ℝ) - 1) 0 := by
      intro y _; have := le_max_left ((degLeft E A y : ℝ) - 1) 0; linarith
    have h2 : ∑ y ∈ B, max ((degLeft E A y : ℝ) - 1) 0 ≤
        ∑ y : R, max ((degLeft E A y : ℝ) - 1) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => le_max_right _ _)
    have h3 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib] at h3
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h3
    have := lqltc219_part1 E D D' hbi A
    have := P1 A hA
    linarith
  refine ⟨fun A hA => ⟨lqltc219_part1 E D D' hbi A, P1 A hA⟩, P2, ?_⟩
  intro B hB
  set A := (Finset.univ : Finset L).filter fun x => ε * D < (degRight E B x : ℝ) with hAdef
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    simp only [Nat.cast_zero, div_zero, zero_sub]
    simp [max_eq_right (by linarith : -ε ≤ 0)]
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hsplit : (∑ x : L, max ((degRight E B x : ℝ) / D - ε) 0) =
      ∑ x ∈ A, ((degRight E B x : ℝ) / D - ε) := by
    rw [hAdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · apply max_eq_left
      rw [sub_nonneg, le_div_iff₀ hDr]; linarith
    · apply max_eq_right
      rw [sub_nonpos, div_le_iff₀ hDr]; linarith
  have hsum : ∑ x ∈ A, ((degRight E B x : ℝ) / D - ε) =
      ((edgeCount E A B : ℝ) - ε * D * A.card) / D := by
    rw [← lqltc219_edge_right, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.sum_div]
    field_simp
  rw [hsplit, hsum]
  apply div_le_div_of_nonneg_right _ hDr.le
  have := P2 A hB B
  linarith

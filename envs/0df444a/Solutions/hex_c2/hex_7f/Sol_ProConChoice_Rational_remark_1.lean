-- Prove2me | solution 1 for ProConChoice.Rational.remark_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T13:45:24.788546+00:00
-- url     : https://prove2.me/submissions/6cc57374-67e1-4753-9956-6dee6d0a1bc2

import Mathlib
import Definitions.hex_38.hex_15.Def_ProConChoice_Rational_Model
import Definitions.hex_bf.hex_10.Def_ProConChoice_Rational_RandomChoice
import Theorems.hex_71.hex_15.Thm_ProConChoice_Rational_integral_step

open Finset ProConChoice.Rational

section Remark1

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Level 1: `λ₁ π = [C X = π 0]` represents `choiceRCF C`. -/
lemma r1_base (C : Finset X → X) :
    Represents 1 (fun π : Fin 1 ↪ X => ((if C univ = π 0 then 1 else 0 : ℤ) : ℝ))
      (choiceRCF C) := by
  intro S hS x _
  have hSu : S = univ := Finset.eq_univ_of_card S (by have := S.card_le_univ; omega)
  subst hSu
  let π₀ : Fin 1 ↪ X := ⟨fun _ => x, fun a b _ => Subsingleton.elim a b⟩
  have hfil : (univ : Finset (Fin 1 ↪ X)).filter (fun π => TopAlong π univ x) = {π₀} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      exact ⟨0, rfl, mem_univ _, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ
      obtain ⟨i, hi, _, _⟩ := hπ
      ext j
      rw [Subsingleton.elim j i, hi]
      rfl
  rw [hfil, sum_singleton]
  simp [choiceRCF, π₀]
  rfl

/-- Iterating `integral_step`: every level `1 ≤ k ≤ |X|` has an integral representation. -/
lemma r1_levels (C : Finset X → X) (hC : IsChoiceFunction C) (k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card X) :
    ∃ lam : (Fin k ↪ X) → ℤ, (∀ π, lam π = -1 ∨ lam π = 0 ∨ lam π = 1) ∧
      Represents k (fun π => (lam π : ℝ)) (choiceRCF C) := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨fun π => if C univ = π 0 then 1 else 0, fun π => ?_, r1_base C⟩
    dsimp only
    split_ifs <;> simp
  | succ k hk ih =>
    obtain ⟨lam, hlam, hrep⟩ := ih (by omega)
    obtain ⟨lam', hlam', -, hrep'⟩ := integral_step C hC k hk (by omega) lam hlam hrep
    exact ⟨lam', hlam', hrep'⟩

/-- Full prefixes are the inverses of orderings. -/
noncomputable def r1_equiv : Ordering X ≃ (Fin (Fintype.card X) ↪ X) where
  toFun σ := σ.symm.toEmbedding
  invFun π := (Equiv.ofBijective π
    ((Fintype.bijective_iff_injective_and_card π).mpr ⟨π.injective, by simp⟩)).symm
  left_inv σ := Equiv.ext fun x => (Equiv.symm_apply_eq _).mpr (by simp)
  right_inv π := by
    ext i
    simp

omit [DecidableEq X] in
lemma r1_isTop_iff (σ : Ordering X) (S : Finset X) (x : X) :
    IsTop σ S x ↔ TopAlong (r1_equiv σ) S x := by
  change IsTop σ S x ↔ ∃ i, σ.symm i = x ∧ x ∈ S ∧ ∀ j, j < i → σ.symm j ∉ S
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨σ x, by simp, hx, fun j hj hjS => ?_⟩
    have := hmin _ hjS
    simp at this
    exact absurd hj (not_lt.mpr this)
  · rintro ⟨i, hi, hx, hmin⟩
    subst hi
    refine ⟨hx, fun y hy => ?_⟩
    by_contra h
    exact hmin (σ y) (by simpa using not_le.mp h) (by simpa using hy)

end Remark1

open ProConChoice.Rational

theorem solution {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset X → X) (hC : IsChoiceFunction C) :
    ∃ M : ProConModel X, ∀ S : Finset X, S.Nonempty → ∀ x ∈ S,
      ((M.pros x S).card : ℤ) - (M.cons x S).card = if C S = x then 1 else 0 := by
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
  · refine ⟨⟨∅, ∅, disjoint_empty_left _⟩, fun S hS => ?_⟩
    obtain ⟨y, _⟩ := hS
    have := Fintype.card_pos_iff.mpr ⟨y⟩
    omega
  obtain ⟨lam, hlam, hrep⟩ := r1_levels C hC _ hpos le_rfl
  refine ⟨⟨univ.filter (fun σ => lam (r1_equiv σ) = 1), univ.filter (fun σ => lam (r1_equiv σ) = -1),
    disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩, fun S hS x hx => ?_⟩
  simp only [ProConModel.pros, ProConModel.cons, filter_filter, card_filter]
  push_cast
  rw [← sum_sub_distrib]
  have hpt : ∀ σ : Ordering X,
      ((if lam (r1_equiv σ) = 1 ∧ IsTop σ S x then 1 else 0 : ℤ) -
        (if lam (r1_equiv σ) = -1 ∧ IsTop σ S x then 1 else 0)) =
        if TopAlong (r1_equiv σ) S x then lam (r1_equiv σ) else 0 := by
    intro σ
    have ht2 := r1_isTop_iff σ S x
    rcases hlam (r1_equiv σ) with h | h | h <;> by_cases ht : IsTop σ S x <;> simp [h, ht, ← ht2]
  rw [sum_congr rfl (fun σ _ => hpt σ),
    Equiv.sum_comp r1_equiv (fun π => if TopAlong π S x then lam π else 0), ← sum_filter]
  have hr := hrep S (by have := hS.card_pos; omega) x hx
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [← hr]
  simp [choiceRCF]

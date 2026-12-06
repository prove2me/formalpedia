-- Prove2me | solution 1 for PvsNP.oracle_exact_witness_preserves_short_and_locked_queries
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T23:31:27.733649+00:00
-- url     : https://prove2.me/submissions/0b214f20-bbcc-4257-ba33-50e8c16556a3

import Mathlib

set_option autoImplicit false

set_option autoImplicit false

namespace PvsNP.OracleCodingRanks

/-- A length budget bounds all clock exponents of the coding blocks it can
see, even when the source index varies with the length budget. -/
theorem visible_exponential_clock (index coefficient degree inputLength cap : ℕ)
    (degreePositive : 0 < degree)
    (visible : 2 ^ (4 + index + 2 ^ degree + (coefficient + 1) * (inputLength + 1)) ≤ cap) :
    2 ^ (coefficient * (inputLength + 1) ^ degree) ≤
      2 ^ ((Nat.log 2 cap) ^ (Nat.log 2 (Nat.log 2 cap))) := by
  let scale := Nat.log 2 cap
  have scaleUpper : 4 + index + 2 ^ degree + (coefficient + 1) * (inputLength + 1) ≤ scale :=
    Nat.le_log_of_pow_le (by decide) visible
  have factor : (coefficient + 1) * (inputLength + 1) ≤ scale :=
    (Nat.le_add_left _ _).trans scaleUpper
  have degreeUpper : degree ≤ Nat.log 2 scale := by
    apply Nat.le_log_of_pow_le (by decide)
    omega
  have coefficientUpper : coefficient ≤ (coefficient + 1) ^ degree := by
    obtain ⟨k, rfl⟩ : ∃ k, degree = k + 1 := ⟨degree - 1, by omega⟩
    rw [pow_succ']
    have positive : 1 ≤ (coefficient + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    calc
      coefficient ≤ (coefficient + 1) * 1 := by omega
      _ ≤ (coefficient + 1) * (coefficient + 1) ^ k := Nat.mul_le_mul_left _ positive
  refine Nat.pow_le_pow_right (by decide) ?_
  calc
    coefficient * (inputLength + 1) ^ degree ≤
        (coefficient + 1) ^ degree * (inputLength + 1) ^ degree :=
      Nat.mul_le_mul_right _ coefficientUpper
    _ = ((coefficient + 1) * (inputLength + 1)) ^ degree := by rw [mul_pow]
    _ ≤ scale ^ degree := Nat.pow_le_pow_left factor _
    _ ≤ scale ^ (Nat.log 2 scale) := Nat.pow_le_pow_right (by
      have one : 1 ≤ (coefficient + 1) * (inputLength + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      exact one.trans factor) degreeUpper

/-- Setting an exact witness bit in an unopened block can preserve a finite
transcript of arbitrarily long queries as well as all short oracle answers. -/
theorem exact_witness_preserves_queries {Address : Type*} [DecidableEq Address]
    (block locked : Finset Address) (rank : Address → ℕ) (cutoff : ℕ)
    (oracle : Address → Bool) (answer : Bool)
    (long : ∀ a ∈ block, cutoff < rank a)
    (openBlock : ∀ a ∈ block, oracle a = false)
    (capacity : locked.card < block.card) :
    ∃ next : Address → Bool,
      (∀ a, oracle a = next a ∨ a ∈ block) ∧
      (∀ a ∈ locked, oracle a = next a) ∧
      (∀ a, rank a ≤ cutoff → oracle a = next a) ∧
      (block.filter (fun a => next a = true)).card = answer.toNat := by
  obtain ⟨fresh, within, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card capacity
  let next := Function.update oracle fresh answer
  refine ⟨next, ?_, ?_, ?_, ?_⟩
  · intro a
    by_cases atFresh : a = fresh
    · exact Or.inr (atFresh ▸ within)
    · exact Or.inl (Function.update_of_ne atFresh answer oracle).symm
  · intro a inside
    have away : a ≠ fresh := fun same => outside (same ▸ inside)
    exact (Function.update_of_ne away answer oracle).symm
  · intro a short
    have away : a ≠ fresh := fun same => (Nat.not_lt_of_ge short) (same ▸ long fresh within)
    exact (Function.update_of_ne away answer oracle).symm
  · have filter : block.filter (fun a => next a = true) = if answer then {fresh} else ∅ := by
      ext a
      by_cases atFresh : a = fresh
      · subst a
        cases answer <;> simp [next, within]
      · by_cases inside : a ∈ block
        · cases answer <;> simp [next, openBlock a inside, atFresh, inside]
        · cases answer <;> simp [inside, atFresh]
    rw [filter]
    cases answer <;> simp

/-- A fresh label remains when the distinct labels associated with committed
addresses and the separately flagged labels together are too few. -/
theorem exists_fresh_block {Address Label : Type*} [DecidableEq Address] [DecidableEq Label]
    (labels flagged : Finset Label) (locked : Finset Address) (labelOf : Address → Label)
    (room : locked.card + flagged.card < labels.card) :
    ∃ i ∈ labels, i ∉ flagged ∧ ∀ a ∈ locked, labelOf a ≠ i := by
  let touched := (locked.image labelOf) ∪ flagged
  have fewer : touched.card < labels.card := by
    exact lt_of_le_of_lt
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)) room
  obtain ⟨i, inside, new⟩ := Finset.exists_mem_notMem_of_card_lt_card fewer
  refine ⟨i, inside, fun old => new (Finset.mem_union_right _ old), ?_⟩
  intro a assigned equal
  exact new (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, assigned, equal⟩))

end PvsNP.OracleCodingRanks

theorem solution {Address : Type*} [DecidableEq Address]
    (block locked : Finset Address) (rank : Address → ℕ) (cutoff : ℕ)
    (oracle : Address → Bool) (answer : Bool)
    (long : ∀ a ∈ block, cutoff < rank a)
    (emptyBlock : ∀ a ∈ block, oracle a = false)
    (capacity : locked.card < block.card) :
    ∃ next : Address → Bool,
      (∀ a, oracle a = next a ∨ a ∈ block) ∧
      (∀ a ∈ locked, oracle a = next a) ∧
      (∀ a, rank a ≤ cutoff → oracle a = next a) ∧
      (block.filter (fun a => next a = true)).card = answer.toNat := by
  exact PvsNP.OracleCodingRanks.exact_witness_preserves_queries
    block locked rank cutoff oracle answer long emptyBlock capacity

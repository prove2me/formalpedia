-- Prove2me | solution 1 for PvsNP.randomized_local_encoding_certificate_bound
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T01:24:01.311089+00:00
-- url     : https://prove2.me/submissions/5e2e9ffb-147c-46ae-aa5a-eb01c8d5f4ab

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Function.Basic
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

theorem solution {Input Seed Output : Type}
    [Fintype Input] [Fintype Seed] [Fintype Output] [DecidableEq Input] [DecidableEq Seed]
    (encode : (Input → Bool) → Seed → Output → Bool) (baseline : Input → Bool)
    (reads : Seed → Output → Finset Input)
    (baseSuccess : Finset Seed) (flipSuccess : Input → Finset Seed)
    (baseLower flipLower distance : ℕ)
    (baseCount : baseLower ≤ baseSuccess.card)
    (flipCount : ∀ i, flipLower ≤ (flipSuccess i).card)
    (determines : ∀ seed j other, (∀ i ∈ reads seed j, baseline i = other i) →
      encode baseline seed j = encode other seed j)
    (separated : ∀ i seed, seed ∈ baseSuccess → seed ∈ flipSuccess i →
      distance ≤ (Finset.univ.filter fun j : Output =>
        encode baseline seed j ≠ encode (Function.update baseline i (!(baseline i))) seed j).card) :
    Fintype.card Input * ((baseLower + flipLower - Fintype.card Seed) * distance) ≤
      ∑ seed : Seed, ∑ j : Output, (reads seed j).card := by
  classical
  let count (i : Input) (seed : Seed) :=
    (Finset.univ.filter fun j : Output => i ∈ reads seed j).card
  have onCommon (i : Input) (seed : Seed) (a : seed ∈ baseSuccess) (b : seed ∈ flipSuccess i) :
      distance ≤ count i seed := by
    apply (separated i seed a b).trans
    apply Finset.card_le_card
    intro j changed
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra absent
    apply (Finset.mem_filter.mp changed).2
    apply determines seed j
    intro coordinate wasRead
    have distinct : coordinate ≠ i := fun eq => absent (eq ▸ wasRead)
    rw [Function.update_of_ne distinct]
  have perInput (i : Input) :
      (baseLower + flipLower - Fintype.card Seed) * distance ≤ ∑ seed : Seed, count i seed := by
    let common := baseSuccess ∩ flipSuccess i
    have unionSize := Finset.card_le_univ (baseSuccess ∪ flipSuccess i)
    have balance := Finset.card_union_add_card_inter baseSuccess (flipSuccess i)
    have many := flipCount i
    have overlap : baseLower + flipLower - Fintype.card Seed ≤ common.card := by
      dsimp [common]
      omega
    calc
      _ ≤ common.card * distance := Nat.mul_le_mul_right distance overlap
      _ = ∑ _seed ∈ common, distance := by simp
      _ ≤ ∑ seed ∈ common, count i seed := by
        apply Finset.sum_le_sum
        intro seed both
        obtain ⟨a, b⟩ := Finset.mem_inter.mp both
        exact onCommon i seed a b
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc
    _ = ∑ _i : Input, ((baseLower + flipLower - Fintype.card Seed) * distance) := by simp
    _ ≤ ∑ i : Input, ∑ seed : Seed, count i seed :=
      Finset.sum_le_sum fun i _ => perInput i
    _ = ∑ seed : Seed, ∑ i : Input, count i seed := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro seed _
      calc
        (∑ i : Input, count i seed) = ∑ i : Input, ∑ j : Output,
            if i ∈ reads seed j then 1 else (0 : ℕ) := by simp [count]
        _ = ∑ j : Output, ∑ i : Input, if i ∈ reads seed j then 1 else (0 : ℕ) :=
          Finset.sum_comm
        _ = _ := by simp

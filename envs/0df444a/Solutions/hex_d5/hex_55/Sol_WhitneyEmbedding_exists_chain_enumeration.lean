-- Prove2me | solution 1 for WhitneyEmbedding.exists_chain_enumeration
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T10:54:06.212897+00:00
-- url     : https://prove2.me/submissions/30a07ab3-1fdf-4b63-bb1a-57dd3adc5210

import Mathlib
open Function Filter Module Set Topology

theorem solution {X : Type*} [TopologicalSpace X]
    (C : Set X) (hC : IsConnected C) (A : ℕ → Set X) (hA : ∀ i, IsOpen (A i))
    (hAne : ∀ i, (A i).Nonempty) (hAC : ⋃ i, A i = C) :
    ∃ τ : ℕ → ℕ, Surjective τ ∧ ∀ k, (A (τ (k + 1)) ∩ ⋃ i ≤ k, A (τ i)).Nonempty := by
  let r : ℕ → ℕ → Prop := fun i j => (A i ∩ A j).Nonempty
  have hrefl : ∀ i, r i i := fun i => by
    show (A i ∩ A i).Nonempty
    rw [inter_self]; exact hAne i
  -- every index is reachable from 0 through overlapping sets
  have hreach : ∀ j, Relation.ReflTransGen r 0 j := by
    intro j
    by_contra hj
    let R := {i | Relation.ReflTransGen r 0 i}
    have hU : IsOpen (⋃ i ∈ R, A i) := isOpen_biUnion fun i _ => hA i
    have hV : IsOpen (⋃ i ∈ Rᶜ, A i) := isOpen_biUnion fun i _ => hA i
    have hcov : C ⊆ (⋃ i ∈ R, A i) ∪ (⋃ i ∈ Rᶜ, A i) := by
      rw [← hAC]
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      by_cases h : i ∈ R
      · exact Or.inl (mem_biUnion h hi)
      · exact Or.inr (mem_biUnion (s := Rᶜ) h hi)
    have hCU : (C ∩ ⋃ i ∈ R, A i).Nonempty := by
      obtain ⟨x, hx⟩ := hAne 0
      exact ⟨x, hAC ▸ mem_iUnion.2 ⟨0, hx⟩,
        mem_biUnion (s := R) Relation.ReflTransGen.refl hx⟩
    have hCV : (C ∩ ⋃ i ∈ Rᶜ, A i).Nonempty := by
      obtain ⟨x, hx⟩ := hAne j
      exact ⟨x, hAC ▸ mem_iUnion.2 ⟨j, hx⟩, mem_biUnion (s := Rᶜ) hj hx⟩
    obtain ⟨x, -, hxU, hxV⟩ := hC.isPreconnected _ _ hU hV hcov hCU hCV
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hxU
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hxV
    exact hb (Relation.ReflTransGen.tail ha ⟨x, hxa, hxb⟩)
  -- each reachable index is the eventual value of an infinite overlapping path from 0
  have hpath : ∀ j, ∃ p : ℕ → ℕ, ∃ n, p 0 = 0 ∧ p n = j ∧ ∀ m, r (p m) (p (m + 1)) := by
    intro j
    have h := hreach j
    induction h with
    | refl => exact ⟨fun _ => 0, 0, rfl, rfl, fun _ => hrefl 0⟩
    | @tail b c _ hbc ih =>
      obtain ⟨p, n, hp0, hpn, hp⟩ := ih
      refine ⟨fun m => if m ≤ n then p m else c, n + 1, by simp [hp0], by simp, fun m => ?_⟩
      rcases lt_trichotomy (m + 1) (n + 1) with h | h | h
      · have h1 : m ≤ n := by omega
        have h2 : m + 1 ≤ n := by omega
        simp only [if_pos h1, if_pos h2]; exact hp m
      · have h1 : m ≤ n := by omega
        have h2 : ¬ m + 1 ≤ n := by omega
        have h3 : m = n := by omega
        simp only [if_pos h1, if_neg h2]; rw [h3, hpn]; exact hbc
      · have h1 : ¬ m ≤ n := by omega
        have h2 : ¬ m + 1 ≤ n := by omega
        simp only [if_neg h1, if_neg h2]; exact hrefl c
  choose p n hp0 hpn hp using hpath
  -- interleave all the paths with Nat.pair
  refine ⟨fun k => p (Nat.unpair k).1 (Nat.unpair k).2, ?_, ?_⟩
  · intro j
    exact ⟨Nat.pair j (n j), by simp [Nat.unpair_pair, hpn]⟩
  · intro k
    obtain ⟨a, b, hk⟩ : ∃ a b, Nat.pair a b = k + 1 := ⟨_, _, Nat.pair_unpair (k + 1)⟩
    rw [← hk]
    simp only [Nat.unpair_pair]
    rcases b with _ | b
    · obtain ⟨x, hx⟩ := hAne 0
      refine ⟨x, by rw [hp0]; exact hx, mem_iUnion₂.2 ⟨0, Nat.zero_le _, ?_⟩⟩
      simpa [hp0] using hx
    · obtain ⟨x, hx1, hx2⟩ := hp a b
      refine ⟨x, hx2, mem_iUnion₂.2 ⟨Nat.pair a b, ?_, ?_⟩⟩
      · have h1 : Nat.pair a b < Nat.pair a (b + 1) := Nat.pair_lt_pair_right a (by omega)
        omega
      · simpa [Nat.unpair_pair] using hx1

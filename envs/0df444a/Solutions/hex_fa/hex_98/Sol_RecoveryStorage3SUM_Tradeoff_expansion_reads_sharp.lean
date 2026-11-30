-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.expansion_reads_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:37:22.636129+00:00
-- url     : https://prove2.me/submissions/8e54b9f1-6d0f-49f3-b5dd-a7f111c9270d

import Mathlib

set_option autoImplicit false

theorem solution (k : ℕ) :
    ∃ (S M : Finset (ℤ × ℤ)) (Ahat : Finset ℤ) (c : ℤ),
      (∀ x ∈ S, x.1 ∈ Ahat) ∧ (∀ x ∈ S, x ∈ M ∨ x.1 + x.2 = c) ∧ Ahat.card ≤ M.card ∧
        M.card = k ∧ S.card = 2 * M.card := by
  set M : Finset (ℤ × ℤ) := (Finset.range k).image (fun i : ℕ => ((i : ℤ), (1 : ℤ))) with hM
  set D : Finset (ℤ × ℤ) := (Finset.range k).image (fun i : ℕ => ((i : ℤ), -(i : ℤ))) with hD
  set Ahat : Finset ℤ := (Finset.range k).image (fun i : ℕ => (i : ℤ)) with hA
  have hMc : M.card = k := by
    rw [hM, Finset.card_image_of_injective _ (fun i j h => by simpa using h), Finset.card_range]
  have hDc : D.card = k := by
    rw [hD, Finset.card_image_of_injective _ (fun i j h => by simpa using h), Finset.card_range]
  have hAc : Ahat.card = k := by
    rw [hA, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hdisj : Disjoint M D := by
    rw [Finset.disjoint_left]
    intro x hxM hxD
    rw [hM, Finset.mem_image] at hxM
    rw [hD, Finset.mem_image] at hxD
    obtain ⟨i, _, rfl⟩ := hxM
    obtain ⟨j, _, hj⟩ := hxD
    have := congrArg Prod.snd hj
    simp at this
    omega
  refine ⟨M ∪ D, M, Ahat, 0, ?_, ?_, ?_, hMc, ?_⟩
  · intro x hx
    rw [Finset.mem_union, hM, hD, Finset.mem_image, Finset.mem_image] at hx
    rw [hA, Finset.mem_image]
    rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨i, hi, rfl⟩
    · exact ⟨i, hi, rfl⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Or.inl h
    · right
      rw [hD, Finset.mem_image] at h
      obtain ⟨i, _, rfl⟩ := h
      simp
  · rw [hAc, hMc]
  · rw [Finset.card_union_of_disjoint hdisj, hMc, hDc]; ring

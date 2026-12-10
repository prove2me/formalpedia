-- Prove2me | solution 1 for GlobalTheory.LeviCT.exists_finset_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T15:28:57.944916+00:00
-- url     : https://prove2.me/submissions/9af40765-8638-4ca1-aacb-2753aaa981c1

import Mathlib
theorem solution {K : Type} (V : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ V] :
    ∃ s : Finset K, ∀ w ∈ V, (∀ k ∈ s, w k = 0) → w = 0 := by
  classical
  let W : Finset K → Submodule ℂ V := fun s =>
    { carrier := {w | ∀ k ∈ s, (w : K → ℂ) k = 0}
      add_mem' := by
        intro a b ha hb k hk
        simp [ha k hk, hb k hk]
      zero_mem' := by intro k hk; simp
      smul_mem' := by
        intro c a ha k hk
        simp [ha k hk] }
  obtain ⟨_, ⟨s0, rfl⟩, hmin⟩ := (wellFounded_lt (α := Submodule ℂ V)).has_min (Set.range W) ⟨W ∅, ⟨∅, rfl⟩⟩
  refine ⟨s0, fun w hw h => ?_⟩
  have hle : ∀ k, W (insert k s0) ≤ W s0 := by
    intro k a hx j hj
    show (a : K → ℂ) j = 0
    exact hx j (Finset.mem_insert_of_mem hj)
  have heq : ∀ k, W (insert k s0) = W s0 := by
    intro k
    by_contra hne
    exact hmin _ ⟨_, rfl⟩ (lt_of_le_of_ne (hle k) hne)
  have hall : ∀ k, (⟨w, hw⟩ : V) ∈ W (insert k s0) := by
    intro k
    rw [heq k]
    exact h
  ext k
  have := hall k k (Finset.mem_insert_self _ _)
  simpa using this

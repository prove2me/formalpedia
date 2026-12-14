-- Prove2me | solution 1 for XOSMax.lemma_8_oracle_test
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:34.562944+00:00
-- url     : https://prove2.me/submissions/1132b7ea-0688-4591-a7c3-8edfe4855796

import Mathlib
import Definitions.hex_d5.hex_66.Def_XOSMax_Represents
import Definitions.hex_59.hex_ce.Def_XOSMax_activeIndices

open XOSMax

theorem solution {E : Type} [DecidableEq E] {k : ℕ} (w : Fin k → E → ℝ)
    (f : Finset E → ℝ) (hw : Represents w f) (X : Finset E) (u : E) (hu : u ∉ X) :
    (f (insert u X) = f X + f {u} ↔
      (activeIndices w f X ∩ activeIndices w f {u}).Nonempty) ∧
    (f (insert u X) = f X + f {u} →
      activeIndices w f (insert u X) = activeIndices w f X ∩ activeIndices w f {u}) := by
  have bound (Y : Finset E) (i : Fin k) : ∑ v ∈ Y, w i v ≤ f Y :=
    (hw Y).2 ⟨i, rfl⟩
  have single (i : Fin k) : w i u ≤ f {u} := by
    simpa using bound {u} i
  have indices (h : f (insert u X) = f X + f {u}) :
      activeIndices w f (insert u X) = activeIndices w f X ∩ activeIndices w f {u} := by
    ext i
    simp only [activeIndices, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.sum_insert hu, Finset.sum_singleton, h]
    constructor
    · intro hi
      constructor <;> linarith only [hi, bound X i, single i]
    · rintro ⟨hx, hu'⟩
      rw [hx, hu', add_comm]
  obtain ⟨j, hj⟩ := (hw (insert u X)).1
  refine ⟨⟨?_, ?_⟩, indices⟩
  · intro h
    rw [← indices h]
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  · rintro ⟨i, hi⟩
    simp only [Finset.mem_inter, activeIndices, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.sum_singleton] at hi
    apply le_antisymm
    · change ∑ v ∈ insert u X, w j v = f (insert u X) at hj
      rw [← hj, Finset.sum_insert hu, add_comm]
      exact add_le_add (bound X j) (single j)
    · have h := bound (insert u X) i
      rw [Finset.sum_insert hu, hi.1, hi.2, add_comm] at h
      exact h

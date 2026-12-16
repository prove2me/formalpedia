-- Prove2me | solution 1 for Sublemma.MO.mo_229999
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:45:48.089+00:00
-- url     : https://prove2.me/submissions/82f6076e-7831-45d2-beb9-3af56eeabbe1

import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card

set_option autoImplicit false

theorem solution : ∀ {S : Type*} [DecidableEq S] (I R : Finset (Finset S)) (A B : Finset S)
    (_hR : R ⊆ I)
    (_hA : A ∈ R)
    (_hB : B ∈ I)
    (_hB' : B ∉ R)
    (_hAB : A ⊆ B),
    ∃ R' : Finset (Finset S), R' ⊆ I ∧ R'.card = R.card ∧
      A ∉ R' ∧ B ∈ R' ∧ R.biUnion id ⊆ R'.biUnion id := by

  intro S _ I R A B hR hA hB hB' hAB
  have hABne : A ≠ B := fun h => hB' (h ▸ hA)
  refine ⟨insert B (R.erase A), ?_, ?_, ?_, Finset.mem_insert_self B (R.erase A), ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hB
    · exact hR (Finset.mem_of_mem_erase hx)
  · have h1 : B ∉ R.erase A := fun h => hB' (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem h1, Finset.card_erase_of_mem hA]
    have h2 : 0 < R.card := Finset.card_pos.mpr ⟨A, hA⟩
    omega
  · intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hABne rfl
    · exact (Finset.notMem_erase A R) h
  · intro x hx
    rw [Finset.mem_biUnion] at hx ⊢
    rcases hx with ⟨y, hy, hxy⟩
    by_cases hyA : y = A
    · have hxA : x ∈ A := hyA ▸ hxy
      exact ⟨B, Finset.mem_insert_self B (R.erase A), hAB hxA⟩
    · exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyA, hy⟩), hxy⟩

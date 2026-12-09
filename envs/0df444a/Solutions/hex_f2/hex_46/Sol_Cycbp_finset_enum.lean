-- Prove2me | solution 1 for Cycbp.finset_enum
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:46:18.46092+00:00
-- url     : https://prove2.me/submissions/2ac64f28-d75e-4a1c-92c3-77d9c3a8f095

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Mathlib.Data.List.GetD

open Cycbp
universe u

/-- An injective enumeration `ℕ → V` of a finset (on the indices `< card`). -/
theorem solution {V : Type u} (A : Finset V) (d : V) : ∃ α : ℕ → V,
    (∀ i, i < A.card → α i ∈ A) ∧ ∀ i j, i < A.card → j < A.card → α i = α j → i = j := by
  refine ⟨fun i => A.toList.getD i d, ?_, ?_⟩
  · intro i hi
    have hl : i < A.toList.length := by rw [Finset.length_toList]; exact hi
    simp only
    rw [List.getD_eq_getElem (hn := hl)]
    exact Finset.mem_toList.mp (List.getElem_mem hl)
  · intro i j hi hj e
    have hl : i < A.toList.length := by rw [Finset.length_toList]; exact hi
    have hl' : j < A.toList.length := by rw [Finset.length_toList]; exact hj
    simp only at e
    rw [List.getD_eq_getElem (hn := hl), List.getD_eq_getElem (hn := hl')] at e
    exact (Finset.nodup_toList A).getElem_inj_iff.mp e

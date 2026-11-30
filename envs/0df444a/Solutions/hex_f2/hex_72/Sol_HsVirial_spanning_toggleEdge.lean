-- Prove2me | solution 1 for HsVirial.spanning_toggleEdge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:20.12706+00:00
-- url     : https://prove2.me/submissions/aa12398b-04be-446a-a6d4-5476041d6a9a

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Definitions.hex_e0.hex_b0.Def_NBCMatroid

set_option autoImplicit true
open HsVirial
open Set
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
omit [Fintype α]
namespace HsVirial
theorem _root_.solution {M : Matroid α} {A : Finset α} {e : α}
    (hA : M.Spanning (A : Set α)) (he : IsNBCandidate M A e) :
    M.Spanning (toggleEdge A e : Set α) := by
  classical
  rcases he with ⟨C, hC, heC, hmax, hsub⟩
  by_cases heA : e ∈ A
  · rw [show toggleEdge A e = A.erase e by simp [toggleEdge, heA]]
    have hEraseGround : (A.erase e : Set α) ⊆ M.E := by
      intro x hx
      exact hA.subset_ground (Finset.mem_of_mem_erase hx)
    have hCErase : (C.erase e : Set α) ⊆ (A.erase e : Set α) := by
      intro x hx
      have hxA : x ∈ A := hsub hx
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, hxA⟩
    have heClosure : e ∈ M.closure (A.erase e : Set α) := by
      apply (M.closure_subset_closure hCErase)
      simpa only [Finset.coe_erase] using
        hC.mem_closure_sdiff_singleton_of_mem (by simpa using heC)
    have hAClosure : (A : Set α) ⊆ M.closure (A.erase e : Set α) := by
      intro x hx
      by_cases hxe : x = e
      · simpa [hxe] using heClosure
      · apply (M.subset_closure (A.erase e : Set α) hEraseGround)
        exact Finset.mem_erase.mpr ⟨hxe, hx⟩
    apply (Matroid.spanning_iff_ground_subset_closure hEraseGround).2
    rw [← hA.closure_eq]
    exact M.closure_subset_closure_of_subset_closure hAClosure
  · rw [show toggleEdge A e = insert e A by simp [toggleEdge, heA]]
    have hInsertGround : (insert e A : Set α) ⊆ M.E := by
      intro x hx
      rcases (by simpa using hx) with rfl | hxA
      · exact hC.subset_ground (by simpa using heC)
      · exact hA.subset_ground hxA
    have hInsertGround' : (↑(insert e A) : Set α) ⊆ M.E := by
      simpa only [Finset.coe_insert] using hInsertGround
    exact hA.superset (hT := hInsertGround') (by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_insert]
      exact Or.inr hx)
end HsVirial

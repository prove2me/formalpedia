-- Prove2me | solution 1 for HsVirial.candidate_smaller_toggle_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:16.935134+00:00
-- url     : https://prove2.me/submissions/07b4965d-0b58-4084-b471-c60e1a384188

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
theorem _root_.solution {M : Matroid α} {A : Finset α}
    {e f : α} (hfe : f < e) :
    IsNBCandidate M (toggleEdge A e) f ↔ IsNBCandidate M A f := by
  constructor
  · intro h
    rcases h with ⟨C, hC, hfC, hmax, hsub⟩
    refine ⟨C, hC, hfC, hmax, ?_⟩
    intro x hx
    have hxe : x ≠ e := by
      intro hxe
      subst x
      have heC : e ∈ C := Finset.mem_of_mem_erase hx
      have hle : e ≤ f := hmax e heC
      exact (not_le_of_gt hfe) hle
    have hxt : x ∈ toggleEdge A e := hsub hx
    by_cases heA : e ∈ A
    · simpa [toggleEdge, heA, hxe] using hxt
    · rcases (by simpa [toggleEdge, heA] using hxt) with hxeq | hxa
      exact (False.elim (hxe hxeq))
      exact hxa
  · intro h
    rcases h with ⟨C, hC, hfC, hmax, hsub⟩
    refine ⟨C, hC, hfC, hmax, ?_⟩
    intro x hx
    have hxA : x ∈ A := hsub hx
    have hxe : x ≠ e := by
      intro hxe
      subst x
      have heC : e ∈ C := Finset.mem_of_mem_erase hx
      have hle : e ≤ f := hmax e heC
      exact (not_le_of_gt hfe) hle
    by_cases heA : e ∈ A
    · simp [toggleEdge, heA, hxe, hxA]
    · simp [toggleEdge, heA, hxA]
end HsVirial

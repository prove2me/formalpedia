-- Prove2me | solution 1 for HsVirial.toggle_mem_badSpanningSubsets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:47.163191+00:00
-- url     : https://prove2.me/submissions/b0064af5-054f-4a5d-8d1f-66a1cb0ca0b3

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Theorems.hex_f2.hex_72.Thm_HsVirial_spanning_toggleEdge
import Theorems.hex_6e.hex_ad.Thm_HsVirial_mem_badSpanningSubsets_iff

set_option autoImplicit true
open HsVirial
open Set
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
namespace HsVirial
theorem _root_.solution {M : Matroid α} {A : Finset α}
    (hA : A ∈ badSpanningSubsets M) :
    toggleEdge A (leastNBCandidate M A (mem_badSpanningSubsets hA).2) ∈
      badSpanningSubsets M := by
  classical
  let e := leastNBCandidate M A (mem_badSpanningSubsets hA).2
  have hc : IsNBCandidate M A e :=
    leastNBCandidate_isCandidate (mem_badSpanningSubsets hA).2
  have hspan : M.Spanning (toggleEdge A e : Set α) :=
    spanning_toggleEdge (mem_badSpanningSubsets hA).1 hc
  have hground : toggleEdge A e ∈ (matroidGround M).powerset := by
    apply Finset.mem_powerset.mpr
    intro x hx
    apply (mem_matroidGround M x).2
    exact hspan.subset_ground hx
  apply mem_badSpanningSubsets_iff.mpr
  refine ⟨?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨hground, hspan⟩
  · have hbad : IsNBCBad M (toggleEdge A e) := by
      exact ⟨e, mem_nbcCandidates.mpr
        ⟨nbcCandidate_mem_ground (candidate_toggleEdge hc), candidate_toggleEdge hc⟩⟩
    exact hbad
end HsVirial

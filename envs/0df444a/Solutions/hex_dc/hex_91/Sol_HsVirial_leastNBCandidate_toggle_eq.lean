-- Prove2me | solution 1 for HsVirial.leastNBCandidate_toggle_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:47.951362+00:00
-- url     : https://prove2.me/submissions/ab6481ec-8afc-4c39-a327-ff1575e06060

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Theorems.hex_ba.hex_42.Thm_HsVirial_leastNBCandidate_le
import Theorems.hex_d8.hex_33.Thm_HsVirial_candidate_smaller_toggle_iff

set_option autoImplicit true
open HsVirial
open Set
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
namespace HsVirial
theorem _root_.solution {M : Matroid α} {A : Finset α}
    (h : IsNBCBad M A) :
    leastNBCandidate M (toggleEdge A (leastNBCandidate M A h))
        (by
          have hc := leastNBCandidate_isCandidate h
          exact ⟨leastNBCandidate M A h,
            mem_nbcCandidates.mpr
              ⟨nbcCandidate_mem_ground (candidate_toggleEdge hc),
                candidate_toggleEdge hc⟩⟩) =
      leastNBCandidate M A h := by
  let e := leastNBCandidate M A h
  let h' : IsNBCBad M (toggleEdge A e) := by
    have hc : IsNBCandidate M A e := leastNBCandidate_isCandidate h
    exact ⟨e, mem_nbcCandidates.mpr
      ⟨nbcCandidate_mem_ground (candidate_toggleEdge hc), candidate_toggleEdge hc⟩⟩
  have he' : IsNBCandidate M (toggleEdge A e)
      (leastNBCandidate M (toggleEdge A e) h') :=
    leastNBCandidate_isCandidate h'
  have hle₁ : leastNBCandidate M (toggleEdge A e) h' ≤ e := by
    apply Finset.min'_le
    have hec : IsNBCandidate M (toggleEdge A e) e :=
      candidate_toggleEdge (leastNBCandidate_isCandidate h)
    exact mem_nbcCandidates.mpr ⟨nbcCandidate_mem_ground hec, hec⟩
  have hle₂ : e ≤ leastNBCandidate M (toggleEdge A e) h' := by
    by_contra hn
    have hlt : leastNBCandidate M (toggleEdge A e) h' < e :=
      lt_of_not_ge hn
    have he_back : IsNBCandidate M A
        (leastNBCandidate M (toggleEdge A e) h') :=
      (candidate_smaller_toggle_iff hlt).mp he'
    exact (not_lt_of_ge (leastNBCandidate_le h he_back)) hlt
  have heq : leastNBCandidate M (toggleEdge A e) h' = e :=
    le_antisymm hle₁ hle₂
  simp [e, heq]
end HsVirial

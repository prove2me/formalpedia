-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.isTriangleCover_E_res
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:41:35.349806+00:00
-- url     : https://prove2.me/submissions/c196d61e-ef74-4d97-876b-625edbc978c2

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Theorems.hex_60.hex_87.Thm_TuzaBelowEightThirds_TuzaEndToEnd_isFreePage_iff_exists_freeApex
import Theorems.hex_fd.hex_7e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_replacement_criterion_P
import Theorems.hex_ec.hex_c6.Thm_TuzaBelowEightThirds_TuzaEndToEnd_singlePage_unique

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : IsTriangleCover G (E_res lt) := by
  intro T hTG hdisj
  have hdisj_A : Disjoint (triEdges T) (packEdges lt.A) :=
    hdisj.mono_right (by intro e he; unfold E_res; simp [he])
  have hdisj_blueP : Disjoint (triEdges T) (blueEdgesP lt) :=
    hdisj.mono_right (by intro e he; unfold E_res; simp [he])
  have hdisj_repB : Disjoint (triEdges T) (repeatedBases lt) :=
    hdisj.mono_right (by intro e he; unfold E_res; simp [he])
  have hdisj_Y : Disjoint (triEdges T) (groupCenters lt) :=
    hdisj.mono_right (by intro e he; unfold E_res; simp [he])
  have hTH : lt.H.IsNClique 3 T := isNClique_deleteEdges_iff.mpr ⟨hTG, hdisj_A⟩
  have hred_le := lt.H_redCount_le_one hTH
  obtain ⟨v0, _⟩ := Finset.card_pos.mp (by rw [hTG.card_eq]; omega : 0 < T.card)
  -- Every blue edge of T is unoccupied in K
  have hblue_unocc : ∀ e ∈ triEdges T, e ∈ packEdges lt.O → e ∉ packEdges lt.K := by
    intro e heT heO heK
    rw [packEdges_union, Finset.mem_union] at heK
    rcases heK with heA | heP
    · exact Finset.disjoint_left.mp hdisj_A heT heA
    · exact Finset.disjoint_left.mp hdisj_blueP heT (Finset.mem_inter.mpr ⟨heP, heO⟩)
  -- T cannot be all blue
  have hred1 : redCount lt.O T = 1 := by
    by_contra hne1
    have hred0 : redCount lt.O T = 0 := by omega
    have hT_blue : triEdges T ⊆ packEdges lt.O := redCount_eq_zero_iff.mp hred0
    have hdisj_P : Disjoint (triEdges T) (packEdges (lt.P \ ∅)) := by
      rw [Finset.sdiff_empty, Finset.disjoint_left]
      intro e heT heP
      exact hblue_unocc e heT (hT_blue heT) (packEdges_mono lt.P_subset_K heP)
    exact replacement_criterion_P lt (Finset.empty_subset _) hTH hdisj_P (x := fun _ => v0)
      (fun _ h => (Finset.notMem_empty _ h).elim) (by simp)
      (fun _ h => (Finset.notMem_empty _ h).elim)
  -- T's unique red edge must lie in packEdges lt.Q (else T enlarges Q)
  let e_red := sourceBase lt.O T hred1
  have he_red_T : e_red ∈ triEdges T := sourceBase_mem_triEdges hred1
  have he_red_isRed : isRed lt.O e_red := sourceBase_isRed hred1
  have he_red_Q : e_red ∈ packEdges lt.Q := by
    by_contra hnotQ
    have hdisj_Q : Disjoint (triEdges T) (packEdges (lt.Q \ ∅)) := by
      rw [Finset.sdiff_empty, Finset.disjoint_left]
      intro e heT heQ
      by_cases heO : e ∈ packEdges lt.O
      · exact hblue_unocc e heT heO (packEdges_mono lt.Q_subset_K heQ)
      · have he_in : e ∈ sourceBaseSet lt.O T := Finset.mem_sdiff.mpr ⟨heT, heO⟩
        rw [sourceBaseSet_eq_singleton hred1, Finset.mem_singleton] at he_in
        change e = e_red at he_in
        exact hnotQ (he_in ▸ heQ)
    exact replacement_criterion_Q lt (Finset.empty_subset _) hTH hred1 hdisj_Q (x := fun _ => v0)
      (fun _ h => (Finset.notMem_empty _ h).elim) (by simp)
      (fun _ h => (Finset.notMem_empty _ h).elim)
  obtain ⟨q, hqQ, he_red_q⟩ := mem_packEdges_iff.mp he_red_Q
  have hq_base : sourceBaseSet lt.O q = {e_red} := by
    have hqred : redCount lt.O q = 1 := (mem_Q_iff.mp hqQ).2
    have hmem : e_red ∈ sourceBaseSet lt.O q := Finset.mem_sdiff.mpr ⟨he_red_q, he_red_isRed⟩
    rw [sourceBaseSet_eq_singleton hqred] at hmem ⊢
    rw [Finset.mem_singleton.mp hmem]
  -- Hence T is a free page of q
  have hFree : IsFreePage lt q T := by
    refine ⟨hqQ, hTH, ?_, ?_⟩
    · rw [hq_base]; exact Finset.singleton_subset_iff.mpr he_red_T
    · intro e he
      rw [Finset.mem_sdiff, hq_base, Finset.mem_singleton] at he
      have heO : e ∈ packEdges lt.O := by
        by_contra hnotO
        have hmem : e ∈ sourceBaseSet lt.O T := Finset.mem_sdiff.mpr ⟨he.1, hnotO⟩
        rw [sourceBaseSet_eq_singleton hred1, Finset.mem_singleton] at hmem
        exact he.2 hmem
      exact Finset.mem_sdiff.mpr ⟨heO, hblue_unocc e he.1 heO⟩
  obtain ⟨x, hx, _⟩ := isFreePage_iff_exists_freeApex.mp hFree
  have hpos : 1 ≤ (freeApices lt q).card := Finset.card_pos.mpr ⟨x, hx⟩
  by_cases h1 : (freeApices lt q).card = 1
  · have hqS : q ∈ singleSources lt := Finset.mem_filter.mpr ⟨hqQ, h1⟩
    have hTeq : T = singlePage lt q := singlePage_unique hqS hFree
    have hqU : q ∈ groupUnion (greedyGroups lt) := (greedyGroups_spec lt).union_eq.symm ▸ hqS
    obtain ⟨g, hg, hqg⟩ := mem_groupUnion_iff.mp hqU
    have hgc_side : g.center ∈ singleSides lt q := (greedyGroups_spec lt).center_mem_each g hg q hqg
    have hgc_T : g.center ∈ triEdges T := by
      rw [hTeq]
      exact (Finset.mem_sdiff.mp hgc_side).1
    have hgc_Y : g.center ∈ groupCenters lt :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, rfl⟩)
    exact Finset.disjoint_left.mp hdisj_Y hgc_T hgc_Y
  · have hqR : q ∈ repeatedSources lt := Finset.mem_filter.mpr ⟨hqQ, by omega⟩
    have he_rep : e_red ∈ repeatedBases lt :=
      Finset.mem_biUnion.mpr ⟨q, hqR, by rw [hq_base]; simp⟩
    exact Finset.disjoint_left.mp hdisj_repB he_red_T he_rep

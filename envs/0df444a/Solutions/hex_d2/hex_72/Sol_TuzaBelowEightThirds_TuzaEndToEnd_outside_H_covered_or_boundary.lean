-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.outside_H_covered_or_boundary
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:41:35.845812+00:00
-- url     : https://prove2.me/submissions/56941277-8d0b-4798-a7e2-abd704ca9b78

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
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2
import Theorems.hex_04.hex_99.Thm_TuzaBelowEightThirds_TuzaEndToEnd_initRules_add_zeroFree_covers_zeroFree_gate
import Theorems.hex_77.hex_cb.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tri_outside_E_init_no_unmarked_spine

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section GeometryHelpers

variable {V : Type*} [DecidableEq V]


end GeometryHelpers


section RegionalBound

variable {V : Type*} [DecidableEq V]


end RegionalBound


section BoundaryGroups

variable {V : Type*} [DecidableEq V]


/-- `initRules` covers every triangle of `G` containing any spine under every coloring. -/
theorem initRules_covers_spine [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {T : Finset V} (hT : G.IsNClique 3 T)
    (hsp : ¬ Disjoint (triEdges T) (allSpines lt.O lt.A)) (c : V → Bool) :
    ¬ Disjoint (triEdges T) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c) := by
  by_cases hsub : triEdges T ⊆ E_init G lt.O lt.A (Q lt.O lt.P)
  · exact initRules_covers_sub_E_init lt.O lt.A (Q lt.O lt.P) hT.card_eq hsub c
  · by_cases hunm : Disjoint (triEdges T) (unmarkedSpines G lt.O lt.A (Q lt.O lt.P))
    · exact (hsp (tri_outside_E_init_no_unmarked_spine lt hT hsub hunm).2.2).elim
    · rw [Finset.not_disjoint_iff] at hunm
      obtain ⟨e, heT, heU⟩ := hunm
      have heEinit : e ∈ E_init G lt.O lt.A (Q lt.O lt.P) := by
        obtain ⟨R, hR, heR⟩ := Finset.mem_biUnion.mp heU
        have hRO : R ∈ lt.O := pairedRoots_subset lt.O lt.A (Finset.mem_sdiff.mp hR).1
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_packEdges_iff.mpr ⟨R, hRO, (Finset.mem_inter.mp heR).1⟩)))
      intro hdisj
      apply Finset.disjoint_left.mp hdisj heT
      cases hc : isCross c e
      · refine mem_firedEdges_iff.mpr ⟨⟨e, fun c => !isCross c e⟩, ?_, by simp [hc], rfl⟩
        rw [initRules, List.mem_append]
        exact Or.inl (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heEinit, rfl⟩)
      · refine mem_firedEdges_iff.mpr ⟨⟨e, fun c => isCross c e⟩, ?_, hc, rfl⟩
        rw [initRules, List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heU, rfl⟩)


end BoundaryGroups


section BoundaryDecomposition

variable {V : Type*} [DecidableEq V]


end BoundaryDecomposition

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {T : Finset V} (hT : G.IsNClique 3 T)
    (hout : ¬ (G.deleteEdges (packEdges lt.A : Set (Sym2 V))).IsNClique 3 T) :
    (∀ c : V → Bool, ¬ Disjoint (triEdges T)
      (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P) ++ zeroFreePageGateRules G lt.O lt.A lt.P) c)) ∨
    IsBoundaryTri G lt.O lt.A lt.P T := by
  by_cases hsub : triEdges T ⊆ E_init G lt.O lt.A (Q lt.O lt.P)
  · left
    intro c hdisj
    exact initRules_covers_sub_E_init lt.O lt.A (Q lt.O lt.P) hT.card_eq hsub c
      (hdisj.mono_right (by rw [firedEdges_append]; exact Finset.subset_union_left))
  · by_cases hsp : ¬ Disjoint (triEdges T) (allSpines lt.O lt.A)
    · left
      intro c hdisj
      exact initRules_covers_spine lt hT hsp c
        (hdisj.mono_right (by rw [firedEdges_append]; exact Finset.subset_union_left))
    · push Not at hsp
      by_cases h0f : ∃ q ∈ zeroFreePageSources G lt.O lt.A lt.P,
          ¬ Disjoint (triEdges T) (sourceGatesA lt.O q)
      · left
        obtain ⟨q, hq, hmq⟩ := h0f
        exact fun c => initRules_add_zeroFree_covers_zeroFree_gate lt hq hmq c
      · right
        push Not at h0f
        -- T avoids unmarked spines (subset of allSpines).
        have hno_unm : Disjoint (triEdges T) (unmarkedSpines G lt.O lt.A (Q lt.O lt.P)) :=
          hsp.mono_right (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset)
        obtain ⟨⟨R_u, hRu, hmeet_u⟩, _, _⟩ :=
          tri_outside_E_init_no_unmarked_spine lt hT hsub hno_unm
        rw [Finset.not_disjoint_iff] at hmeet_u
        obtain ⟨e, heT, heRu⟩ := hmeet_u
        have hmeetA : ¬ Disjoint (triEdges T) (packEdges lt.A) := fun hd =>
          hout (isNClique_deleteEdges_iff.mpr ⟨hT, hd⟩)
        rw [Finset.not_disjoint_iff] at hmeetA
        obtain ⟨g, hgT, hgA⟩ := hmeetA
        have hgNotO : g ∉ packEdges lt.O := by
          intro hgO
          obtain ⟨A_g, hAgA, hgAg⟩ := mem_packEdges_iff.mp hgA
          obtain ⟨R_g, hRgO, hgRg⟩ := mem_packEdges_iff.mp hgO
          have hRgp : R_g ∈ pairedRoots lt.O lt.A :=
            mem_pairedRoots_iff.mpr ⟨hRgO, A_g, hAgA, fun hd => Finset.disjoint_left.mp hd hgAg hgRg⟩
          have hAg_eq : outerPageOf lt.O lt.A R_g = A_g :=
            outerPageOf_eq_of_mem lt.valid.O_pack (fun _ h => lt.card_le_O_card h)
              lt.valid.A_pack lt.valid.A_one_blue hRgO hAgA
              (fun hd => Finset.disjoint_left.mp hd hgAg hgRg)
          exact Finset.disjoint_left.mp hsp hgT
            (Finset.mem_biUnion.mpr ⟨R_g, hRgp, Finset.mem_inter.mpr ⟨hgRg, hAg_eq.symm ▸ hgAg⟩⟩)
        have hex_rho : ∃ rho ∈ triEdges T, rho ∉ E_init G lt.O lt.A (Q lt.O lt.P) := by
          by_contra hall; push Not at hall; exact hsub hall
        obtain ⟨rho, hrhoT, hrhoNot⟩ := hex_rho
        have heO : e ∈ packEdges lt.O := mem_packEdges_iff.mpr ⟨R_u, unpairedRoots_subset _ _ hRu, heRu⟩
        have hgEinit : g ∈ E_init G lt.O lt.A (Q lt.O lt.P) :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hgA))
        have heEinit : e ∈ E_init G lt.O lt.A (Q lt.O lt.P) :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ heO))
        have hge : g ≠ e := fun h => hgNotO (h ▸ heO)
        have hgr : g ≠ rho := fun h => hrhoNot (h ▸ hgEinit)
        have her : e ≠ rho := fun h => hrhoNot (h ▸ heEinit)
        have hET : triEdges T = {g, e, rho} := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            by_contra hnot
            have hsub3 : ({g, e, rho} : Finset (Sym2 V)) ⊆ triEdges T := by
              intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl <;> assumption
            have hcard3 : ({g, e, rho} : Finset (Sym2 V)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [her]
              · simp [hge, hgr]
            have h4 := Finset.card_le_card (Finset.insert_subset hx hsub3)
            rw [Finset.card_insert_of_notMem hnot, hcard3, card_triEdges_of_card_three hT.card_eq] at h4
            omega
          · rw [card_triEdges_of_card_three hT.card_eq]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [her]
            · simp [hge, hgr]
        refine ⟨hT, g, e, rho, hET, Finset.mem_sdiff.mpr ⟨hgA, hgNotO⟩, ⟨R_u, hRu, heRu⟩, ?_, hrhoNot⟩
        intro q hqQ hnoF heq
        have hq0 : q ∈ zeroFreePageSources G lt.O lt.A lt.P := by
          classical exact Finset.mem_filter.mpr ⟨hqQ, hnoF⟩
        exact Finset.disjoint_left.mp (h0f q hq0) heT (Finset.mem_inter.mpr ⟨heq, heO⟩)

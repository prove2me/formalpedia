-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.page_avail_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:02:56.989146+00:00
-- url     : https://prove2.me/submissions/1bb9a57c-661d-4e4f-9225-87ac3d49353e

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
import Definitions.hex_93.hex_80.Def_TuzaBelowEightThirds_TuzaAppendixB_part5

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J q : Finset V}
    (hJG : G.IsNClique 3 J) (hdisj : Disjoint (triEdges J) (E_page lt))
    (hqA : q ∈ pageAvailSources lt) (d : GateData lt J q) :
    (candApices lt q \ J).Nonempty ∧
    ∀ y ∈ candApices lt q \ J,
      y ∈ freeApices lt q ∧ Disjoint (triEdges (freePageOf lt.O q y)) (triEdges J) := by
  have hsub_free : ∀ y ∈ candApices lt q \ J,
      y ∈ freeApices lt q ∧ Disjoint (triEdges (freePageOf lt.O q y)) (triEdges J) := by
    intro y hy
    rw [Finset.mem_sdiff] at hy
    have hyf : y ∈ freeApices lt q := candApices_subset lt q hy.1
    refine ⟨hyf, (freePage_disjoint_tri_iff d.hq_eq d.hbase d.hverts d.hab
      (mem_triEdges_mk_iff.mp d.hgate_J).1 d.hb_not_J hyf).mpr hy.2⟩
  refine ⟨?_, hsub_free⟩
  obtain ⟨w, _, _, hzw, hJ_eq, _⟩ := tri_destruct_of_mem_triEdges hJG.card_eq d.hgate_J
  have hinter_sub : candApices lt q ∩ J ⊆ {w} := by
    intro y hy
    rw [Finset.mem_inter] at hy
    have hynotq : y ∉ q := notMem_of_isFreePage_freePageOf
      (mem_freeApices_iff.mp (candApices_subset lt q hy.1))
    rw [hJ_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy.2 with rfl | rfl | rfl
    · exact (hynotq d.a_mem).elim
    · exact (hynotq d.z_mem).elim
    · exact Finset.mem_singleton_self _
  rw [pageAvailSources, Finset.mem_union] at hqA
  rcases hqA with hQL | hRep
  · have ⟨hceq, hcard1⟩ := candApices_eq_of_mem_Q_L hQL
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
    have hx_not_J : x ∉ J := by
      intro hxJ
      have hxw : x = w := Finset.mem_singleton.mp (hinter_sub
        (Finset.mem_inter.mpr ⟨by rw [hx_eq]; simp, hxJ⟩))
      subst hxw
      have hzx_J : s(d.z, x) ∈ triEdges J := by
        have h1 : s(d.z, x) ∈ triEdges ({d.a, d.z, x} : Finset V) :=
          mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hzw⟩
        have h2 : triEdges ({d.a, d.z, x} : Finset V) = triEdges J := congrArg triEdges hJ_eq.symm
        exact h2 ▸ h1
      have hzx_G : s(d.z, x) ∈ G.edgeFinset := triEdges_subset_edgeFinset_of_isNClique hJG hzx_J
      have hzx_hinge : s(d.z, x) ∈ hingeEdgeSet lt q := by
        rw [hingeEdgeSet_eq_singleton d.hapex (hceq.symm.trans hx_eq)]; simp
      have hzx_E : s(d.z, x) ∈ E_page lt := by
        unfold E_page E0_page allDelta deltaEdges
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨q, hQL, Finset.mem_inter.mpr ⟨hzx_hinge, hzx_G⟩⟩)))
      exact Finset.disjoint_left.mp hdisj hzx_J hzx_E
    exact ⟨x, Finset.mem_sdiff.mpr ⟨by rw [hx_eq]; simp, hx_not_J⟩⟩
  · have hqR : q ∈ repeatedSources lt := (Finset.mem_sdiff.mp hRep).1
    have hcard2 := card_candApices_of_mem_repeated hqR
    have hle1 : (candApices lt q ∩ J).card ≤ 1 := by
      calc
        (candApices lt q ∩ J).card ≤ ({w} : Finset V).card := Finset.card_le_card hinter_sub
        _ = 1 := Finset.card_singleton _
    have hsum := Finset.card_inter_add_card_sdiff (candApices lt q) J
    exact Finset.card_pos.mp (by omega)

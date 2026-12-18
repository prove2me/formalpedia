-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.page_common_head_choice
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:05:46.533251+00:00
-- url     : https://prove2.me/submissions/9ebf1f9b-8f2d-4a53-9312-609bbc89cb9d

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
import Theorems.hex_fe.hex_29.Thm_TuzaBelowEightThirds_TuzaEndToEnd_page_avail_nonempty

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section SourceDecomposition

variable {V : Type*} [DecidableEq V]


end SourceDecomposition


section ReplacementAndCollisions

variable {V : Type*} [DecidableEq V]


end ReplacementAndCollisions


section ContactClassification

variable {V : Type*} [DecidableEq V]


end ContactClassification


section GreedyGrouping

variable {V : Type*} [DecidableEq V]


end GreedyGrouping


section PageCovers

variable {V : Type*} [DecidableEq V]


/-- Helper: in a common-head pair (`d₁.z = d₂.z`), if `q₁ ∈ Q_L` and
`q₂ ∈ repeatedSources \ (Q0 ∪ Qrep)`, then the unique free apex of `q₁`
cannot equal `d₂.b`. -/
 theorem page_common_head_QL_ne_b {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J q₁ q₂ : Finset V}
    (hq1L : q₁ ∈ Q_L lt) (hq2R : q₂ ∈ repeatedSources lt \ (Q0_page lt ∪ Qrep_page lt))
    (d₁ : GateData lt J q₁) (d₂ : GateData lt J q₂) (hhead : d₁.z = d₂.z)
    {y₁ : V} (hy1 : y₁ ∈ candApices lt q₁) : y₁ ≠ d₂.b := by
  intro hEq
  subst hEq
  have ⟨hceq, hc1⟩ := candApices_eq_of_mem_Q_L hq1L
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
  have hyx : d₂.b = x := Finset.mem_singleton.mp (hx ▸ hy1)
  have hfree1 : freeApices lt q₁ = {d₂.b} := hceq.symm.trans (hyx ▸ hx)
  have hq2Q : q₂ ∈ lt.Q := repeatedSources_subset_Q lt (Finset.mem_sdiff.mp hq2R).1
  have hgate_q2 : s(d₂.b, d₂.z) ∈ sourceGates lt.O q₂ := by rw [d₂.hgates]; simp
  have hgate_G : s(d₂.z, d₂.b) ∈ G.edgeFinset := by
    rw [Sym2.eq_swap]
    exact triEdges_subset_edgeFinset_of_isNClique (lt.Q_pack_G.1 q₂ hq2Q)
      (sourceGates_subset_triEdges lt.O q₂ hgate_q2)
  have hhinge : s(d₂.z, d₂.b) ∈ hingeEdgeSet lt q₁ := by
    rw [hingeEdgeSet_eq_singleton d₁.hapex hfree1, hhead]; simp
  have hin_E0 : s(d₂.b, d₂.z) ∈ E0_page lt := by
    rw [Sym2.eq_swap]
    unfold E0_page allDelta deltaEdges
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨q₁, hq1L, Finset.mem_inter.mpr ⟨hhinge, hgate_G⟩⟩)
  have hq2_Q0 : q₂ ∈ Q0_page lt := Finset.mem_filter.mpr
    ⟨(Finset.mem_sdiff.mp hq2R).1,
      fun hd => Finset.disjoint_left.mp hd hgate_q2 hin_E0⟩
  exact (Finset.mem_sdiff.mp hq2R).2 (Finset.mem_union_left _ hq2_Q0)


end PageCovers

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J q₁ q₂ : Finset V}
    (hTH : lt.H.IsNClique 3 J) (hdisj : Disjoint (triEdges J) (E_page lt))
    (hq1A : q₁ ∈ pageAvailSources lt) (hq2A : q₂ ∈ pageAvailSources lt) (hne : q₁ ≠ q₂)
    (d₁ : GateData lt J q₁) (d₂ : GateData lt J q₂) (hhead : d₁.z = d₂.z) :
    ∃ y₁ ∈ candApices lt q₁ \ J, ∃ y₂ ∈ candApices lt q₂ \ J,
      Disjoint (triEdges (freePageOf lt.O q₁ y₁)) (triEdges (freePageOf lt.O q₂ y₂)) := by
  have hJG : G.IsNClique 3 J := (isNClique_deleteEdges_iff.mp hTH).1
  have hq1Q : q₁ ∈ lt.Q := pageAvailSources_subset_Q lt hq1A
  have hq2Q : q₂ ∈ lt.Q := pageAvailSources_subset_Q lt hq2A
  have ha12 : d₁.a ≠ d₂.a := by
    intro hEq
    have hm1 : s(d₁.a, d₁.z) ∈ triEdges q₁ :=
      sourceGates_subset_triEdges lt.O q₁ (by rw [d₁.hgates]; simp)
    have hm2 : s(d₁.a, d₁.z) ∈ triEdges q₂ := by
      rw [hEq, hhead]
      exact sourceGates_subset_triEdges lt.O q₂ (by rw [d₂.hgates]; simp)
    exact hne (owner_eq_of_mem_triEdges lt.Q_pack_G hq1Q hq2Q hm1 hm2)
  have hdisj_of_not_pair : ∀ y₁ ∈ candApices lt q₁ \ J, ∀ y₂ ∈ candApices lt q₂ \ J,
      ¬ (y₁ = d₂.b ∧ y₂ = d₁.b) →
      Disjoint (triEdges (freePageOf lt.O q₁ y₁)) (triEdges (freePageOf lt.O q₂ y₂)) := by
    intro y₁ hy1 y₂ hy2 hnp
    by_contra hcoll
    have hcls := freePage_collision_classification hq1Q hq2Q hne hTH
      d₁.hab d₁.haz d₁.hbz d₂.hab d₂.haz d₂.hbz d₁.hq_eq d₂.hq_eq
      d₁.hbase d₂.hbase d₁.hverts d₂.hverts d₁.hgate_J d₂.hgate_J
      d₁.hb_not_J d₂.hb_not_J (candApices_subset lt q₁ (Finset.mem_sdiff.mp hy1).1)
      (candApices_subset lt q₂ (Finset.mem_sdiff.mp hy2).1)
      (Finset.mem_sdiff.mp hy1).2 (Finset.mem_sdiff.mp hy2).2 hcoll
    rcases hcls with ⟨haEq, _⟩ | ⟨_, hy1b, hy2b, _⟩
    · exact ha12 haEq
    · exact hnp ⟨hy1b, hy2b⟩
  obtain ⟨y10, hy10⟩ := (page_avail_nonempty hJG hdisj hq1A d₁).1
  obtain ⟨y20, hy20⟩ := (page_avail_nonempty hJG hdisj hq2A d₂).1
  rw [pageAvailSources, Finset.mem_union] at hq1A hq2A
  rcases hq1A with h1L | h1R <;> rcases hq2A with h2L | h2R
  · -- Both in Q_L
    have h1f := (candApices_eq_of_mem_Q_L h1L).1
    have h2f := (candApices_eq_of_mem_Q_L h2L).1
    obtain ⟨x1, hx1⟩ := Finset.card_eq_one.mp (candApices_eq_of_mem_Q_L h1L).2
    obtain ⟨x2, hx2⟩ := Finset.card_eq_one.mp (candApices_eq_of_mem_Q_L h2L).2
    have hy1_eq : y10 = x1 := Finset.mem_singleton.mp (hx1 ▸ (Finset.mem_sdiff.mp hy10).1)
    have hy2_eq : y20 = x2 := Finset.mem_singleton.mp (hx2 ▸ (Finset.mem_sdiff.mp hy20).1)
    have hp1 : freePageOf lt.O q₁ y10 = singlePage lt q₁ := by
      rw [hy1_eq, singlePage_eq_freePageOf (h1f.symm.trans hx1)]
    have hp2 : freePageOf lt.O q₂ y20 = singlePage lt q₂ := by
      rw [hy2_eq, singlePage_eq_freePageOf (h2f.symm.trans hx2)]
    refine ⟨y10, hy10, y20, hy20, ?_⟩
    rw [hp1, hp2]
    exact Q_L_pages_pairwise_disjoint lt h1L h2L hne
  · -- q₁ ∈ Q_L, q₂ ∈ Q_>=2 \ (Q0 ∪ Qrep)
    have hne_b := page_common_head_QL_ne_b h1L h2R d₁ d₂ hhead (Finset.mem_sdiff.mp hy10).1
    exact ⟨y10, hy10, y20, hy20, hdisj_of_not_pair y10 hy10 y20 hy20 (fun h => hne_b h.1)⟩
  · -- q₁ ∈ Q_>=2 \ (Q0 ∪ Qrep), q₂ ∈ Q_L
    have hne_b := page_common_head_QL_ne_b h2L h1R d₂ d₁ hhead.symm (Finset.mem_sdiff.mp hy20).1
    exact ⟨y10, hy10, y20, hy20, hdisj_of_not_pair y10 hy10 y20 hy20 (fun h => hne_b h.2)⟩
  · -- Both in Q_>=2 \ (Q0 ∪ Qrep): cannot force (d₂.b, d₁.b), else reciprocal
    by_contra hall
    push Not at hall
    have hforce : ∀ y₁ ∈ candApices lt q₁ \ J, ∀ y₂ ∈ candApices lt q₂ \ J,
        y₁ = d₂.b ∧ y₂ = d₁.b := by
      intro y₁ hy1 y₂ hy2
      by_contra hnp
      exact hall y₁ hy1 y₂ hy2 (hdisj_of_not_pair y₁ hy1 y₂ hy2 hnp)
    have hX1 : candApices lt q₁ \ J = {d₂.b} := by
      ext y; simp only [Finset.mem_singleton]
      exact ⟨fun hy => (hforce y hy y20 hy20).1,
        fun h => h ▸ (hforce y10 hy10 y20 hy20).1 ▸ hy10⟩
    have hX2 : candApices lt q₂ \ J = {d₁.b} := by
      ext y; simp only [Finset.mem_singleton]
      exact ⟨fun hy => (hforce y10 hy10 y hy).2,
        fun h => h ▸ (hforce y10 hy10 y20 hy20).2 ▸ hy20⟩
    have hJ_eq : J = {d₁.z, d₁.a, d₂.a} := by
      have hsub : ({d₁.z, d₁.a, d₂.a} : Finset V) ⊆ J := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact (mem_triEdges_mk_iff.mp d₁.hgate_J).2.1
        · exact (mem_triEdges_mk_iff.mp d₁.hgate_J).1
        · exact (mem_triEdges_mk_iff.mp d₂.hgate_J).1
      have hc3 : ({d₁.z, d₁.a, d₂.a} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [ha12]
        · simp [d₁.haz.symm, hhead ▸ d₂.haz.symm]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc3, hJG.card_eq])).symm
    have hcand1_eq : candApices lt q₁ = {d₂.a, d₂.b} := by
      have hc2 := card_candApices_of_mem_repeated (Finset.mem_sdiff.mp h1R).1
      have hsub : candApices lt q₁ ⊆ {d₂.a, d₂.b} := by
        intro y hy
        by_cases hyJ : y ∈ J
        · have hynotq := notMem_of_isFreePage_freePageOf
            (mem_freeApices_iff.mp (candApices_subset lt q₁ hy))
          rw [hJ_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hyJ
          rcases hyJ with rfl | rfl | rfl
          · exact (hynotq d₁.z_mem).elim
          · exact (hynotq d₁.a_mem).elim
          · simp
        · have hmem : y ∈ ({d₂.b} : Finset V) := hX1 ▸ Finset.mem_sdiff.mpr ⟨hy, hyJ⟩
          rw [Finset.mem_singleton.mp hmem]; simp
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair d₂.hab, hc2])
    have hcand2_eq : candApices lt q₂ = {d₁.a, d₁.b} := by
      have hc2 := card_candApices_of_mem_repeated (Finset.mem_sdiff.mp h2R).1
      have hsub : candApices lt q₂ ⊆ {d₁.a, d₁.b} := by
        intro y hy
        by_cases hyJ : y ∈ J
        · have hynotq := notMem_of_isFreePage_freePageOf
            (mem_freeApices_iff.mp (candApices_subset lt q₂ hy))
          rw [hJ_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hyJ
          rcases hyJ with rfl | rfl | rfl
          · exact (hynotq (hhead ▸ d₂.z_mem)).elim
          · simp
          · exact (hynotq d₂.a_mem).elim
        · have hmem : y ∈ ({d₁.b} : Finset V) := hX2 ▸ Finset.mem_sdiff.mpr ⟨hy, hyJ⟩
          rw [Finset.mem_singleton.mp hmem]; simp
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair d₁.hab, hc2])
    have hrecip : IsReciprocal lt q₁ q₂ := by
      refine ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1R).1,
          fun h => (Finset.mem_sdiff.mp h1R).2 (Finset.mem_union_left _ h)⟩,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h2R).1,
          fun h => (Finset.mem_sdiff.mp h2R).2 (Finset.mem_union_left _ h)⟩,
        hne, by rw [d₁.hapex, d₂.hapex, hhead],
        by rw [hcand1_eq, d₂.hverts], by rw [hcand2_eq, d₁.hverts]⟩
    rcases (Qrep_page_spec lt).2.2 q₁ q₂ hrecip with h1rep | h2rep
    · exact (Finset.mem_sdiff.mp h1R).2 (Finset.mem_union_right _ h1rep)
    · exact (Finset.mem_sdiff.mp h2R).2 (Finset.mem_union_right _ h2rep)

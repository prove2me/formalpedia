-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.nu_eq_sum_compGraph
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:07.454709+00:00
-- url     : https://prove2.me/submissions/b00f4d51-81cb-4802-a3bd-96daa12400be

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

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section TrianglesAndPackings

variable {V : Type*} [DecidableEq V]


end TrianglesAndPackings

section Invariants

variable {V : Type*} [Fintype V] [DecidableEq V]


end Invariants

section ClusterDecomposition

variable {V : Type*} [DecidableEq V]


variable [Fintype V]


theorem isNClique_compGraph_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : (triInterGraph G).ConnectedComponent} {T : Finset V} :
    (compGraph G C).IsNClique 3 T ↔ T ∈ compTris G C := by
  constructor
  · intro hTc
    have hTG : G.IsNClique 3 T := hTc.mono (compGraph_le G C)
    obtain ⟨e, heT⟩ := triEdges_nonempty_of_card_three hTc.card_eq
    have heC : e ∈ compEdges G C := by
      obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_triEdges_iff.mp heT
      have hadj := hTc.isClique hu hv huv
      rw [compGraph, SimpleGraph.fromEdgeSet_adj] at hadj
      exact Finset.mem_coe.mp hadj.1
    obtain ⟨T', hT'C, heT'⟩ := mem_packEdges_iff.mp heC
    obtain ⟨hT'G, hmk'⟩ := mem_compTris_iff.mp hT'C
    refine mem_compTris_iff.mpr ⟨hTG, ?_⟩
    rw [← hmk']
    apply SimpleGraph.ConnectedComponent.eq.mpr
    by_cases hEq : (⟨T, hTG⟩ : { S : Finset V // G.IsNClique 3 S }) = ⟨T', hT'G⟩
    · rw [hEq]
    · exact SimpleGraph.Adj.reachable ⟨hEq, fun hdisj =>
        Finset.disjoint_left.mp hdisj heT heT'⟩
  · intro hTC
    obtain ⟨hTG, _⟩ := mem_compTris_iff.mp hTC
    refine ⟨fun u hu v hv huv => ?_, hTG.card_eq⟩
    rw [compGraph, SimpleGraph.fromEdgeSet_adj]
    refine ⟨Finset.mem_coe.mpr (mem_packEdges_iff.mpr
      ⟨T, hTC, mem_triEdges_mk_iff.mpr ⟨hu, hv, huv⟩⟩), huv⟩

theorem disjoint_compEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    {C₁ C₂ : (triInterGraph G).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (compEdges G C₁) (compEdges G C₂) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨T₁, hT₁, heT₁⟩ := mem_packEdges_iff.mp he1
  obtain ⟨T₂, hT₂, heT₂⟩ := mem_packEdges_iff.mp he2
  obtain ⟨h1G, hmk1⟩ := mem_compTris_iff.mp hT₁
  obtain ⟨h2G, hmk2⟩ := mem_compTris_iff.mp hT₂
  apply hne
  rw [← hmk1, ← hmk2]
  apply SimpleGraph.ConnectedComponent.eq.mpr
  by_cases hEq : (⟨T₁, h1G⟩ : { S : Finset V // G.IsNClique 3 S }) = ⟨T₂, h2G⟩
  · rw [hEq]
  · exact SimpleGraph.Adj.reachable ⟨hEq, fun hdisj =>
      Finset.disjoint_left.mp hdisj heT₁ heT₂⟩


end ClusterDecomposition


section LexOptimal

variable {V : Type*} [DecidableEq V]


end LexOptimal


section IndependentDomains

variable {V : Type*} [DecidableEq V]


end IndependentDomains


section ColoringCalculus


end ColoringCalculus


section KonigBipartite

variable {α β : Type*}


end KonigBipartite

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]
variable [Fintype V]

theorem solution (G : SimpleGraph V) [DecidableRel G.Adj] :
    nu G = ∑ C : (triInterGraph G).ConnectedComponent, nu (compGraph G C) := by
  apply le_antisymm
  · obtain ⟨P, hP, hPcard⟩ := exists_max_packing G
    have hPpart : P = Finset.univ.biUnion (fun C => P ∩ compTris G C) := by
      ext T
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · intro hTP
        have hTG := hP.1 T hTP
        exact ⟨(triInterGraph G).connectedComponentMk ⟨T, hTG⟩, hTP,
          mem_compTris_iff.mpr ⟨hTG, rfl⟩⟩
      · rintro ⟨_, hTP, _⟩
        exact hTP
    have hpw : Set.PairwiseDisjoint (Finset.univ : Finset (triInterGraph G).ConnectedComponent)
        (fun C => P ∩ compTris G C) := fun C₁ _ C₂ _ hne =>
      (disjoint_compTris hne).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← hPcard, hPpart, Finset.card_biUnion hpw]
    apply Finset.sum_le_sum
    intro C _
    have hPC : IsTrianglePacking (compGraph G C) (P ∩ compTris G C) := by
      refine ⟨fun T hT => isNClique_compGraph_iff.mpr (Finset.mem_inter.mp hT).2,
        hP.2.mono (Finset.coe_subset.mpr Finset.inter_subset_left)⟩
    exact card_le_nu hPC
  · choose Popt hPopt_pack hPopt_card using fun C => exists_max_packing (compGraph G C)
    have hsub_edges : ∀ C, packEdges (Popt C) ⊆ compEdges G C := by
      intro C e he
      obtain ⟨T, hTP, heT⟩ := mem_packEdges_iff.mp he
      have hTC : T ∈ compTris G C := isNClique_compGraph_iff.mp ((hPopt_pack C).1 T hTP)
      exact mem_packEdges_iff.mpr ⟨T, hTC, heT⟩
    have hpw_P : Set.PairwiseDisjoint (Finset.univ : Finset (triInterGraph G).ConnectedComponent)
        Popt := by
      intro C₁ _ C₂ _ hne
      exact Finset.disjoint_left.mpr fun T h1 h2 =>
        Finset.disjoint_left.mp (disjoint_compTris hne)
          (isNClique_compGraph_iff.mp ((hPopt_pack C₁).1 T h1))
          (isNClique_compGraph_iff.mp ((hPopt_pack C₂).1 T h2))
    have hU_pack : IsTrianglePacking G (Finset.univ.biUnion Popt) := by
      refine ⟨?_, ?_⟩
      · intro T hT
        obtain ⟨C, _, hTC⟩ := Finset.mem_biUnion.mp hT
        exact ((hPopt_pack C).1 T hTC).mono (compGraph_le G C)
      · intro T₁ h1 T₂ h2 hne
        obtain ⟨C₁, _, hT₁⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp h1)
        obtain ⟨C₂, _, hT₂⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp h2)
        by_cases hC : C₁ = C₂
        · subst hC
          exact (hPopt_pack C₁).2 hT₁ hT₂ hne
        · exact Finset.disjoint_left.mpr fun e he1 he2 =>
            Finset.disjoint_left.mp (disjoint_compEdges hC)
              (hsub_edges C₁ (mem_packEdges_iff.mpr ⟨T₁, hT₁, he1⟩))
              (hsub_edges C₂ (mem_packEdges_iff.mpr ⟨T₂, hT₂, he2⟩))
    have hle := card_le_nu hU_pack
    rw [Finset.card_biUnion hpw_P] at hle
    simpa only [hPopt_card] using hle

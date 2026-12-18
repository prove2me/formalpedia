-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.one_le_nu_compGraph
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:02:45.050141+00:00
-- url     : https://prove2.me/submissions/f69cf91d-1146-4143-a32f-a86a662d1d8b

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

theorem solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (triInterGraph G).ConnectedComponent) : 1 ≤ nu (compGraph G C) := by
  obtain ⟨T, hTC⟩ := compTris_nonempty G C
  have hTc : (compGraph G C).IsNClique 3 T := isNClique_compGraph_iff.mpr hTC
  simpa using card_le_nu (isTrianglePacking_singleton hTc)

-- Prove2me | Theorems.hex_08.hex_2c.Thm_TuzaBelowEightThirds_TuzaEndToEnd_untouched_boundary_source_and_free_page
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.untouched_boundary_source_and_free_page
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T21:00:22.43004+00:00
-- url     : https://prove2.me/theorems/082cd3ca-fd13-5507-b9fe-ac98ab2ae221
-- title:
--   Unique boundary source and forced root-meeting of free pages at untouched positions
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$ and source set $Q = Q(O, P)$. Let $T$ be a boundary triangle whose position $R = \mathrm{posOfBoundary}(O, A, T)$ belongs to $\mathrm{untouchedPairedRoots}(O, A, Q)$, and let $q = \mathrm{boundarySource}(O, P, T)$. Then:
--
--   $$
--   q \in Q, \quad E(T) \cap E(q) \ne \emptyset, \quad \mathrm{hasFreePage}(G, O, A, P, q), \quad \bigl(\forall\, q' \in Q,\; E(T) \cap E(q') \ne \emptyset \implies q' = q\bigr),
--   $$
--
--   and every free page $F$ of $q$ (`IsFreePageA G O A P q F`) must share an edge with $R$:
--
--   $$
--   \forall\, F,\quad \mathrm{IsFreePageA}(G, O, A, P, q, F) \implies E(F) \cap E(R) \ne \emptyset.
--   $$
--
--   This key lemma drives both uniqueness consequences for untouched boundary triangles: distinct untouched positions have distinct boundary sources, and each link serves as the boundary source of at most one untouched boundary triangle.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix A (TuzaAppendixA.lean)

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

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.untouched_boundary_source_and_free_page [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (lt : LexTriple G) {T : Finset V}
    (hT : IsBoundaryTri G lt.O lt.A lt.P T)
    (hR_unt : posOfBoundary lt.O lt.A T ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P)) :
    boundarySource lt.O lt.P T ∈ Q lt.O lt.P ∧
    ¬ Disjoint (triEdges T) (triEdges (boundarySource lt.O lt.P T)) ∧
    hasFreePage G lt.O lt.A lt.P (boundarySource lt.O lt.P T) ∧
    (∀ q' ∈ Q lt.O lt.P, ¬ Disjoint (triEdges T) (triEdges q') →
      q' = boundarySource lt.O lt.P T) ∧
    (∀ F : Finset V, IsFreePageA G lt.O lt.A lt.P (boundarySource lt.O lt.P T) F →
      ¬ Disjoint (triEdges F) (triEdges (posOfBoundary lt.O lt.A T))) := by sorry

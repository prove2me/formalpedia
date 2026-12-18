-- Prove2me | Theorems.hex_04.hex_99.Thm_TuzaBelowEightThirds_TuzaEndToEnd_initRules_add_zeroFree_covers_zeroFree_gate
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.initRules_add_zeroFree_covers_zeroFree_gate
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:54:17.744961+00:00
-- url     : https://prove2.me/theorems/0499e04b-3631-58ba-9e6e-3d3a93d4db3b
-- title:
--   Initial and zero-free-page gate rules cover every triangle meeting a zero-free-page gate
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, let $q \in \mathrm{zeroFreePageSources}(G, O, A, P)$ be a source in $Q(O, P)$ admitting no free page, and let $T \subseteq V$ be any vertex set whose edge set $E(T)$ intersects the blue gates $\mathrm{sourceGatesA}(O, q) = E(q) \cap E(O)$ of $q$. Then for every vertex 2-coloring $c : V \to \mathrm{Bool}$,
--
--   $$
--   E(T) \cap \mathrm{firedEdges}\bigl(\mathrm{initRules}(G, O, A, Q) \mathbin{+\!+} \mathrm{zeroFreePageGateRules}(G, O, A, P),\, c\bigr) \ne \emptyset.
--   $$
--
--   This ensures that triangles outside $H$ using a blue gate of a zero-free-page source are already covered deterministically across all colorings, justifying their exclusion from boundary triangles.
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

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.initRules_add_zeroFree_covers_zeroFree_gate [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (lt : LexTriple G) {T : Finset V} {q : Finset V}
    (hq : q ∈ zeroFreePageSources G lt.O lt.A lt.P)
    (hmeet : ¬ Disjoint (triEdges T) (sourceGatesA lt.O q)) (c : V → Bool) :
    ¬ Disjoint (triEdges T)
      (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P) ++ zeroFreePageGateRules G lt.O lt.A lt.P) c) := by sorry

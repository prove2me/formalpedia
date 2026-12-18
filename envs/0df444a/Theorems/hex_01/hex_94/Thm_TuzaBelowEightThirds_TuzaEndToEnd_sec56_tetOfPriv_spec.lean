-- Prove2me | Theorems.hex_01.hex_94.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_tetOfPriv_spec
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.sec56_tetOfPriv_spec
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:28.336743+00:00
-- url     : https://prove2.me/theorems/01949dc8-d9b6-572a-99b1-ab74645c54ee
-- title:
--   Tetrahedral Mark Specification for Private Singleton-Group Sources
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$ with $K = A \cup P$, and let $q \in Q_L^{\mathrm{priv}}$ be a private source in a singleton greedy group with unique free page $F_q$. The canonical tetrahedron $u = \mathrm{sec56\_tetOfPriv}(q)$ on vertex set $u.\mathrm{verts} = q \cup F_q$ with designated edges $e_1$ (the red base of $q$) and $e_2$ (the hinge of $q$) forms a $4$-vertex clique $K_4$ in $G$ with edge set
--
--   $$
--   E(u.\mathrm{verts}) = E(q) \cup E(F_q) \cup \mathrm{hinge}(q),
--   $$
--
--   such that $e_1, e_2 \in E(u.\mathrm{verts})$ are vertex-disjoint opposite red edges relative to $O$, $\mathrm{base}(q) = \{e_1\}$, $\mathrm{hinge}(q) = \{e_2\}$, and $e_2 \notin E(K)$. This certifies all local $K_4$ and designated-edge axioms for the $j$ representative tetrahedral marks used in Section 4.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 4 (TuzaSection56.lean)

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.sec56_tetOfPriv_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {q : Finset V} (hq : q ∈ Q_L_priv lt) :
    let u := sec56_tetOfPriv lt hq
    G.IsNClique 4 u.verts ∧
    tetEdges u.verts = triEdges q ∪ triEdges (singlePage lt q) ∪ hingeEdgeSet lt q ∧
    u.desig1 ∈ tetEdges u.verts ∧
    u.desig2 ∈ tetEdges u.verts ∧
    EdgesVertexDisjoint u.desig1 u.desig2 ∧
    isRed lt.O u.desig1 ∧
    isRed lt.O u.desig2 ∧
    u.desig2 ∉ packEdges lt.K ∧
    hingeEdgeSet lt q = {u.desig2} ∧
    sourceBaseSet lt.O q = {u.desig1} := by sorry

-- Prove2me | Theorems.hex_28.hex_9a.Thm_TuzaBelowEightThirds_TuzaEndToEnd_corresponding_side_lemma_graph
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.corresponding_side_lemma_graph
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:53:38.235941+00:00
-- url     : https://prove2.me/theorems/289a2a46-d2b3-5448-9e8e-6d9937053c23
-- title:
--   Corresponding-Side Lemma for Set-Aside Boundary Triangles
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$, and let $\Theta$ be a set-aside boundary triangle at an untouched paired root $R' = \mathrm{pos}(\Theta)$ with single boundary source $q = \{a, b, z\}$ having red base $\{a, b\}$ and unique free apex $x$. If the gate $\{a, z\}$ lies on a paired root $R \in O$, then the unique free page $F_q = \{a, b, x\}$ meets $R'$ on the corresponding side $\{b, x\}$ and avoids $\{a, x\}$:
--
--   $$
--   \{b, x\} \in E(R') \quad \land \quad \{a, x\} \notin E(R').
--   $$
--
--   This geometric lock-in both confines singleton-group set-aside links to $Q_L^{\mathrm{safe}}$ (Corollary 3.4) and forces all remaining set-aside triangles from a group of size $\delta \ge 4$ onto a single untouched position.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3.1, Lemma 3.3 (TuzaSection34.lean)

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
import Std
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.corresponding_side_lemma_graph [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {Theta q R R' : Finset V} {a b z x : V}
    (hTheta : IsSetAsideBoundary G lt.O lt.A lt.P Theta)
    (hq_bs : boundarySource lt.O lt.P Theta = q)
    (hR'_pos : posOfBoundary lt.O lt.A Theta = R')
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hq_eq : q = {a, b, z})
    (hbase : sourceBaseSet lt.O q = {s(a, b)})
    (hverts : sourceBaseVerts lt.O q = {a, b})
    (hfree : freeApices lt q = {x})
    (hR_paired : R ∈ pairedRoots lt.O lt.A)
    (haz_R : s(a, z) ∈ triEdges R) :
    s(b, x) ∈ triEdges R' ∧ s(a, x) ∉ triEdges R' := by sorry

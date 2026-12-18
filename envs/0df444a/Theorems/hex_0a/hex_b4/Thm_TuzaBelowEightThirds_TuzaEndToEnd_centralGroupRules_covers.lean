-- Prove2me | Theorems.hex_0a.hex_b4.Thm_TuzaBelowEightThirds_TuzaEndToEnd_centralGroupRules_covers
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.centralGroupRules_covers
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:51:50.967971+00:00
-- url     : https://prove2.me/theorems/0ab4fae0-7626-58aa-a834-d50245a49303
-- title:
--   Coverage of Central Two-Gate Check Triangles by Central Group Rules
-- statement:
--   Let $g$ be a nonsingleton greedy page group ($|g.\mathrm{sources}| \ge 2$) in a lexicographically optimal three-packing $(O, A, P)$ of $G = (V, E)$, let $q_1, q_2 \in \mathrm{selectedSet}(g)$ be distinct selected sources, and let $J$ be a two-gate check triangle with $\mathrm{checkSources}(J) = \{q_1, q_2\}$ meeting both $q_1$ and $q_2$ on their central gates. For every vertex two-coloring $c : V \to \{0, 1\}$ under which $J$ avoids the edges fired by the initial rules $\mathcal{R}_{\mathrm{init}}$, the central group rules $\mathcal{R}_c(g)$ cover $J$:
--
--   $$
--   E(J) \cap \mathrm{firedEdges}(\mathcal{R}_{\mathrm{init}}, c) = \varnothing \implies E(J) \cap \mathrm{firedEdges}(\mathcal{R}_c(g), c) \ne \varnothing.
--   $$
--
--   This verifies that the bounded-cost vertex cover chosen on the triangle-free central contact graph $G_c$ covers every central check triangle among the selected pages of $g$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3.2, Proposition 3.5 (TuzaSection34.lean)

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
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.centralGroupRules_covers [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {g : PageGroup V} (hg : g ∈ greedyGroups lt)
    (hge2 : 2 ≤ g.sources.card)
    {q₁ q₂ J : Finset V} (hq1 : q₁ ∈ selectedSet g) (hq2 : q₂ ∈ selectedSet g) (hne : q₁ ≠ q₂)
    (hJ : IsCheckTri lt J) (hcs : checkSources lt J = {q₁, q₂})
    (hh1 : ¬ Disjoint (triEdges J) (centralGateSet lt g.center q₁))
    (hh2 : ¬ Disjoint (triEdges J) (centralGateSet lt g.center q₂))
    {c : V → Bool}
    (huncov : Disjoint (triEdges J) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c)) :
    ¬ Disjoint (triEdges J) (firedEdges (centralGroupRules lt hg) c) := by sorry

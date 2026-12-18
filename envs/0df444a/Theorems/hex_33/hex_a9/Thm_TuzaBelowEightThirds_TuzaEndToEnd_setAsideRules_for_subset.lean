-- Prove2me | Theorems.hex_33.hex_a9.Thm_TuzaBelowEightThirds_TuzaEndToEnd_setAsideRules_for_subset
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.setAsideRules_for_subset
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:13.588984+00:00
-- url     : https://prove2.me/theorems/33a9c47c-0fa2-56c0-adb1-694173be543b
-- title:
--   Position-capped coloring rules covering any subset of untouched boundary triangles
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$ and untouched paired roots $U_{\mathrm{unt}} = \mathrm{untouchedPairedRoots}(O, A, Q)$. For any finite set $S_{\mathrm{rem}}$ of boundary triangles whose boundary positions lie in $U_{\mathrm{unt}}$, writing $S_{\mathrm{rem}}(R') = \{T \in S_{\mathrm{rem}} : \mathrm{posOfBoundary}(O, A, T) = R'\}$, there exists a list $\mathcal{R}$ of two-coloring rules such that
--
--   $$
--   8 \sum_{r \in \mathcal{R}} \mathrm{ruleCount}(r) \le \Biggl(2 \sum_{R' \in U_{\mathrm{unt}}} \min\bigl(|S_{\mathrm{rem}}(R')|,\, 2\bigr)\Biggr) \cdot 2^{|V|},
--   $$
--
--   and for every $T \in S_{\mathrm{rem}}$ and every coloring $c : V \to \mathrm{Bool}$ on which `initRules` does not fire an edge of $T$, $\mathcal{R}$ fires at least one edge of $T$. This position-level cap allows switching from individual weight-2 boundary rules to a single weight-4 group rule whenever three or more set-aside triangles share a position.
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

theorem TuzaBelowEightThirds.TuzaEndToEnd.setAsideRules_for_subset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (S_rem : Finset (Finset V))
    (hS : ∀ T ∈ S_rem, IsBoundaryTri G lt.O lt.A lt.P T ∧
      posOfBoundary lt.O lt.A T ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P)) :
    ∃ rules : List (ColorRule V),
      8 * (rules.map ruleCount).sum ≤
        (2 * ∑ R' ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P),
          min (S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R')).card 2) *
        2 ^ Fintype.card V ∧
      (∀ T ∈ S_rem, ∀ c : V → Bool,
        Disjoint (triEdges T) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c) →
        ¬ Disjoint (triEdges T) (firedEdges rules c)) := by sorry

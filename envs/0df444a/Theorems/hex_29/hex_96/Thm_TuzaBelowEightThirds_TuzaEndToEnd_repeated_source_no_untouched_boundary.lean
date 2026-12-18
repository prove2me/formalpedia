-- Prove2me | Theorems.hex_29.hex_96.Thm_TuzaBelowEightThirds_TuzaEndToEnd_repeated_source_no_untouched_boundary
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.repeated_source_no_untouched_boundary
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:56:49.471226+00:00
-- url     : https://prove2.me/theorems/29967e2a-9a1e-5d6d-aa47-1635f12849f6
-- title:
--   Repeated-Source Exclusion for Untouched Boundary Triangles
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$ with one-red source family $Q \subseteq P$, and let $\Theta$ be any boundary triangle whose associated paired root $R' = \mathrm{pos}(\Theta)$ is untouched by $Q$. Then the boundary source $q(\Theta) \in Q$ does not belong to the set $Q_{\mathrm{rep}}$ of repeated sources (sources having at least two free pages):
--
--   $$
--   q(\Theta) \notin Q_{\mathrm{rep}}.
--   $$
--
--   Together with the existence of a free page for every untouched boundary source, this forces every set-aside boundary triangle to come from a single source belonging to a unique greedy page group.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3.1, Lemma 3.2 (TuzaSection34.lean)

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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.repeated_source_no_untouched_boundary [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {Theta : Finset V}
    (hTheta : IsBoundaryTri G lt.O lt.A lt.P Theta)
    (hR'_unt : posOfBoundary lt.O lt.A Theta ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P)) :
    boundarySource lt.O lt.P Theta ∉ repeatedSources lt := by sorry

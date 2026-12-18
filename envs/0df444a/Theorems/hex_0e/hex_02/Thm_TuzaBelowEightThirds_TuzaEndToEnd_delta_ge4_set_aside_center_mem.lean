-- Prove2me | Theorems.hex_0e.hex_02.Thm_TuzaBelowEightThirds_TuzaEndToEnd_delta_ge4_set_aside_center_mem
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.delta_ge4_set_aside_center_mem
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:51:58.846168+00:00
-- url     : https://prove2.me/theorems/0e0229d8-4299-5603-b484-37f437596de7
-- title:
--   Group Center Containment in Untouched Positions for Groups of Size at Least Four
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of $G = (V, E)$, let $g$ be a greedy page group of size $\delta = |g.\mathrm{sources}| \ge 4$, and let $T$ be a set-aside boundary triangle whose boundary source $q = q(T)$ lies in $g.\mathrm{sources}$ and whose edges avoid `crossCoveredGates`. Then the group center edge $g.\mathrm{center}$ lies in the untouched paired root $R' = \mathrm{pos}(T)$:
--
--   $$
--   g.\mathrm{center} \in E\bigl(\mathrm{pos}(T)\bigr).
--   $$
--
--   Because the blue edge $g.\mathrm{center}$ belongs to a unique root of $O$, this forces every remaining set-aside boundary triangle from a $\delta \ge 4$ group onto the same untouched position, capping the group's contribution at $2$.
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
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.delta_ge4_set_aside_center_mem [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {g : PageGroup V} (hg : g ∈ greedyGroups lt) (hge4 : 4 ≤ g.sources.card)
    {T : Finset V} (hT : IsSetAsideBoundary G lt.O lt.A lt.P T)
    (hdisj : Disjoint (triEdges T) (crossCoveredGates lt))
    (hqg : boundarySource lt.O lt.P T ∈ g.sources) :
    g.center ∈ triEdges (posOfBoundary lt.O lt.A T) := by sorry

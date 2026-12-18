-- Prove2me | Theorems.hex_15.hex_46.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swapO_pack
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.swapO_pack
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:56.651677+00:00
-- url     : https://prove2.me/theorems/154676a8-3602-5f01-9455-20c4d432be76
-- title:
--   Exchanging a subset of paired roots with their outer pages preserves a triangle packing
-- statement:
--   Let $G = (V, E)$ be a simple graph, let $O$ be a triangle packing in $G$, let $A$ be a packing of 1-blue triangles relative to $O$, and let $S \subseteq \mathrm{pairedRoots}(O, A)$ be any subset of paired roots. Define $\mathrm{swapO}(O, A, S) = (O \setminus S) \cup \{\mathrm{outerPageOf}(O, A, R) : R \in S\}$. Then
--
--   $$
--   \mathrm{IsTrianglePacking}\bigl(G,\, \mathrm{swapO}(O, A, S)\bigr).
--   $$
--
--   Position swapping is the central perturbation tool in Appendix A, used both to analyze boundary triangles at untouched positions and to lift the regional bound by the bipartite matching size $\mu$.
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

theorem TuzaBelowEightThirds.TuzaEndToEnd.swapO_pack {G : SimpleGraph V} {O A S : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1) (hS : S ⊆ pairedRoots O A) :
    IsTrianglePacking G (swapO O A S) := by sorry

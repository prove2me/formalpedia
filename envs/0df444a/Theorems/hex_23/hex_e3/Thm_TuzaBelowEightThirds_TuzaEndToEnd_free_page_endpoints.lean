-- Prove2me | Theorems.hex_23.hex_e3.Thm_TuzaBelowEightThirds_TuzaEndToEnd_free_page_endpoints
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.free_page_endpoints
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:53:38.888728+00:00
-- url     : https://prove2.me/theorems/23e3d21a-c49d-506b-a47c-ab0e0fb0ecc0
-- title:
--   Exact Free-Page Endpoint Inequalities ($r = 2$ and $r = 13/4$)
-- statement:
--   Let $G$ be a finite simple undirected graph on a finite vertex type $V$ (with decidable equality and adjacency) containing at least one triangle ($1 \le \nu(G)$). Then there exists a subgraph $J$ on the same vertex type $V$ (namely the reduced free-page subgraph $J_0$) satisfying both exact integer endpoint inequalities of the parametric dual interval $2 \le r \le 13/4$:
--
--   $$531\,\tau(G) + 20 + 6\,\nu(J) \le 1415\,\nu(G) + 3\,\tau(J)$$
--
--   and
--
--   $$2784\,\tau(G) + 105 + 39\,\nu(J) \le 7420\,\nu(G) + 12\,\tau(J).$$
--
--   Because $(\tau(J), \nu(J))$ remain explicit rather than bounded by a fixed prior ratio, these two endpoint inequalities enable finite-extremum elimination directly to the exact Möbius fixed point $r_* = (85 + \sqrt{382633})/264$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 7 (Equations (7.1)-(7.2)) / TuzaFixedPoint.lean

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
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Std
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.free_page_endpoints
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnu : 1 ≤ nu G) :
    ∃ J : SimpleGraph V, ∃ d : DecidableRel J.Adj, letI := d;
      531 * tau G + 20 + 6 * nu J ≤ 1415 * nu G + 3 * tau J ∧
      2784 * tau G + 105 + 39 * nu J ≤ 7420 * nu G + 12 * tau J := by sorry

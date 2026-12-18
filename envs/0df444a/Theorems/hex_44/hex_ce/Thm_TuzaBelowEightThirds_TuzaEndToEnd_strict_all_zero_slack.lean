-- Prove2me | Theorems.hex_44.hex_ce.Thm_TuzaBelowEightThirds_TuzaEndToEnd_strict_all_zero_slack
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.strict_all_zero_slack
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:44.654646+00:00
-- url     : https://prove2.me/theorems/44ce3738-7d3f-5818-b608-33231173ed5f
-- title:
--   Strict All-Zero Coloring Slack in Scaled Rule Weights ($8\tau(G) + 1 \le W$)
-- statement:
--   Let $G$ be a simple undirected graph on a finite vertex type $V$ (with decidable equality and adjacency), let `rules : List (ColorRule V)` be a finite list of two-coloring cover rules, and let $W \in \mathbb{N}$. Suppose that `firedEdges rules c` is a triangle cover of $G$ for every coloring $c : V \to \mathrm{Bool}$, that $8 \sum_{r \in \mathrm{rules}} \mathrm{ruleCount}(r) \le W \cdot 2^{|V|}$, and that on the constant all-false coloring $c_0 \equiv \mathrm{false}$ the set of fired edges strictly exceeds $\tau(G)$ in size:
--
--   $$\tau(G) < \bigl|\mathrm{firedEdges}(\mathrm{rules}, c_0)\bigr|.$$
--
--   Then the scaled weight bound tightens by at least one full unit:
--
--   $$8\,\tau(G) + 1 \le W.$$
--
--   This theorem formalizes the constant-coloring surplus of Section 7: on any graph with $\nu(G) \ge 1$ and $3\tau(G) \le 8\nu(G)$, the all-zero coloring selects at least $3\nu(G) > \tau(G)$ edges, supplying the unit slack that produces the additive cluster terms $70\,c_\Delta(G)$ and $43315\,c_\Delta(G)$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 7 (Proof of Theorem 1.1) / TuzaCore.lean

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

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset

theorem TuzaBelowEightThirds.TuzaEndToEnd.strict_all_zero_slack {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rules : List (ColorRule V)) (W : ℕ)
    (hcov : ∀ c : V → Bool, IsTriangleCover G (firedEdges rules c))
    (hstrict0 : tau G < (firedEdges rules (fun _ => false)).card)
    (hW : 8 * (rules.map ruleCount).sum ≤ W * 2 ^ Fintype.card V) :
    8 * tau G + 1 ≤ W := by sorry

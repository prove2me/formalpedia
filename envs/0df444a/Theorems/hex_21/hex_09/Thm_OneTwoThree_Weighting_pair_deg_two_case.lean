-- Prove2me | Theorems.hex_21.hex_09.Thm_OneTwoThree_Weighting_pair_deg_two_case
-- name    : OneTwoThree.Weighting.pair_deg_two_case
-- status  : Proved
-- author  : @OvermanOu
-- created : 2026-12-10T02:43:18.801689+00:00
-- url     : https://prove2.me/theorems/2109254e-1c06-5cd7-a8d7-0a9f4eb142f2
-- title:
--   Section 3 (pp. 12–13) — connected graphs with an adjacent degree-2 pair
-- statement:
--   Let $G = (V, E)$ be a finite graph with two adjacent vertices $x, y \in V$ of degree $2$ such that the induced subgraph $G[V \setminus \{x, y\}]$ is connected. Then $G$ admits a vertex-coloring edge-weighting $\omega : E \to \{1, 2, 3\}$.
-- source:
--   Ralph Keusch, A Solution to the 1-2-3 Conjecture, arXiv:2303.02611, Section 3 (Proof of Theorem 1, case $\deg(x) = \deg(y) = 2$), pp. 12–13

import Mathlib
import Definitions.hex_e6.hex_4f.Def_OneTwoThree_Weighting_Setting

namespace OneTwoThree.Weighting

open Finset SimpleGraph

theorem pair_deg_two_case {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    (hconn : (G.induce ({x, y}ᶜ : Set V)).Connected)
    (hx : G.degree x = 2) (hy : G.degree y = 2) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by sorry

end OneTwoThree.Weighting

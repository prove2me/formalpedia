-- Prove2me | Theorems.hex_0d.hex_1c.Thm_ChenCapacityTerminals_Exact_Oracle_integral_flow_cut_answer
-- name    : ChenCapacityTerminals.Exact.Oracle.integral_flow_cut_answer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:22:43.854546+00:00
-- url     : https://prove2.me/theorems/0d1c8510-508a-5602-a836-154f207b920b
-- title:
--   Integer capacities admit an integral arc-indexed maximum flow with a minimum $s$-$t$ cut
-- statement:
--   This is the integrality fact used by the source whenever it clears denominators before a flow computation, stated for the mission's arc-indexed flow interface. In Corollary 5.1: "After clearing the denominator, choose an integral maximum flow in the assignment network. Its assigned shares in scaled units are integers." In Section 4: "The thresholds $U$ and original capacities are integral."
--
--   Let $G$ be a valid loopless directed multigraph on $V$ whose arc records have nonnegative integer capacities, and let $s\ne t$ be vertices of $V$. Then there are an arc-indexed flow $x$ and a vertex set $X$ such that:
--   1. $(x,X)$ is a flow-cut answer: $0\le x_i\le c_i$ on every arc record, $x$ conserves flow at every vertex of $V\setminus\{s,t\}$, $X$ is an $s$-$t$ sink side, and the divergence of $x$ at $s$ equals $f(X)$;
--   2. $X$ is a minimum $s$-$t$ sink side;
--   3. every entry $x_i$ is an integer.
--
--   Parallel arc records receive individual integral flow values.
--
--   **Formalization Note.** Flow-cut answers are the mission predicate `FlowCutAnswer`, and optimality is `OptimalPair`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1 ('After clearing the denominator, choose an integral maximum flow') and Section 4 ('The thresholds U and original capacities are integral'); integrality theorem of maximum flows.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem integral_flow_cut_answer (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (hZ : ∀ e ∈ G.arcs, ∃ n : ℤ, e.capacity = n)
    (s t : ℕ) (hs : s ∈ G.vertices) (ht : t ∈ G.vertices) (hst : s ≠ t) :
    -- with integer capacities there is an integral arc-indexed maximum flow with a minimum cut
    ∃ (flow : ℕ → ℝ) (X : Finset ℕ), FlowCutAnswer G s t flow X ∧ OptimalPair G s t X ∧
      ∀ i, ∃ n : ℤ, flow i = n := by sorry

end ChenCapacityTerminals.Exact.Oracle

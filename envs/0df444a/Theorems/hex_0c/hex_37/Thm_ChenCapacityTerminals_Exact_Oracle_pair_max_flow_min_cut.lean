-- Prove2me | Theorems.hex_0c.hex_37.Thm_ChenCapacityTerminals_Exact_Oracle_pair_max_flow_min_cut
-- name    : ChenCapacityTerminals.Exact.Oracle.pair_max_flow_min_cut
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:59:20.717121+00:00
-- url     : https://prove2.me/theorems/0c37607f-43ff-57f0-b001-f01a4aff069d
-- title:
--   Fixed-pair max-flow/min-cut on mission networks: an $r$-$t$ flow of value $\lambda(r,t)$ and a sink side attaining it
-- statement:
--   This is the fixed-pair max-flow/min-cut duality on the mission's networks, which every "fixed-pair minimum cut" of the paper relies on. Examples: "Probe its terminals by separate original $r$-to-terminal minimum cuts" (Section 4), and "A singleton call runs a fixed-pair minimum cut in that graph" (proof of Theorem 3.2).
--
--   Let $G$ be a valid loopless directed network on the vertex set $V$, and let $r\ne t$ be vertices of $V$. Write $c(u,v)$ for the total capacity of the arcs from $u$ to $v$ and $f(X)$ for the capacity entering $X$. Then there are a number $\mathrm{val}$, an $r$-to-$t$ flow $g$ and an $r$-to-$t$ sink side $X$ such that:
--   1. $0\le g(u,v)\le c(u,v)$ for all ordered pairs, and $g$ is conserved at every vertex other than $r$ and $t$;
--   2. the net inflow of $g$ at $t$ is $\mathrm{val}$;
--   3. $X\subseteq V$ contains $t$ but not $r$, and $f(X)=\mathrm{val}$;
--   4. every $r$-to-$t$ sink side $Y$ satisfies $\mathrm{val}\le f(Y)$.
--
--   In particular the minimum $r$-to-$t$ cut value $\lambda(r,t)$ is attained, and a single maximum flow certifies it.
--
--   **Formalization Note.** Sink sides are the mission's `PairSide G r t X`, and $f$ is `cut G`. The flow is a function on ordered pairs of natural-number labels, bounded by `weight G {u} {v}`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), fixed-pair minimum cuts used in Section 3 (proof of Theorem 3.2: 'A singleton call runs a fixed-pair minimum cut in that graph') and Section 4 (schedule step 1); Ford-Fulkerson max-flow/min-cut theorem.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

namespace ChenCapacityTerminals.Exact.Oracle

theorem pair_max_flow_min_cut (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (r t : ℕ) (hr : r ∈ G.vertices) (ht : t ∈ G.vertices) (hrt : r ≠ t) :
    ∃ (val : ℝ) (g : ℕ → ℕ → ℝ) (X : Finset ℕ),
      -- g is an r-to-t flow bounded by the pair capacities ...
      (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight G {u} {v}) ∧
      (∀ v ∈ G.vertices, v ≠ r → v ≠ t →
        (G.vertices.sum fun u => g u v) - (G.vertices.sum fun w => g v w) = 0) ∧
      -- ... of value val delivered at t ...
      (G.vertices.sum fun u => g u t) - (G.vertices.sum fun w => g t w) = val ∧
      -- ... and val is the cut value of an r-to-t sink side X, the least such value
      PairSide G r t X ∧ cut G X = val ∧
      ∀ Y : Finset ℕ, PairSide G r t Y → val ≤ cut G Y := by sorry

end ChenCapacityTerminals.Exact.Oracle

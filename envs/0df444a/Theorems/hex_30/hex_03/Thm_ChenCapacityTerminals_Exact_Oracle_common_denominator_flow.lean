-- Prove2me | Theorems.hex_30.hex_03.Thm_ChenCapacityTerminals_Exact_Oracle_common_denominator_flow
-- name    : ChenCapacityTerminals.Exact.Oracle.common_denominator_flow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:37:32.310099+00:00
-- url     : https://prove2.me/theorems/3003bcd9-96b5-5790-8558-a67eaae66c3d
-- title:
--   Capacities in $\frac1D\mathbb Z$ admit a maximum flow in $\frac1D\mathbb Z$ with a minimum cut
-- statement:
--   This is the integrality step after clearing denominators in the source. In Section 4: "To test conditioning, clear the single polynomially bounded denominator of $\eta_d$." In the proof of Corollary 5.1: "After clearing the denominator, choose an integral maximum flow in the assignment network. Its assigned shares in scaled units are integers."
--
--   Let $G$ be a valid loopless directed multigraph on $V$, let $D\ge1$ be an integer, and suppose every capacity is a multiple of $1/D$:
--   $$
--   D\,c_i\in\mathbb Z\qquad\text{for every arc } i .
--   $$
--   Then for all $s\ne t$ in $V$ there are an arc-indexed flow $x$ and a vertex set $X$ such that:
--   1. $(x,X)$ is a flow-cut answer for $(G,s,t)$: $x$ is feasible, conserved away from $s,t$, and $\operatorname{div}_x(s)=f(X)$;
--   2. $X$ is a minimum $s$-$t$ sink side;
--   3. every flow value lies in $\frac1D\mathbb Z$, that is, $D\,x_i\in\mathbb Z$ for all $i$.
--
--   So in scaled units the maximum flow is integral, as used for the assignment shares in Corollary 5.1.
--
--   **Formalization Note.** Flow-cut answers are the mission predicate `FlowCutAnswer`, and minimum sides are `OptimalPair`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 ('clear the single polynomially bounded denominator of eta_d') and proof of Corollary 5.1 ('After clearing the denominator, choose an integral maximum flow ... assigned shares in scaled units are integers').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem common_denominator_flow (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (D : ℕ) (hD : 0 < D)
    -- every capacity has denominator dividing D
    (hZ : ∀ e ∈ G.arcs, ∃ n : ℤ, (D : ℝ) * e.capacity = n)
    (s t : ℕ) (hs : s ∈ G.vertices) (ht : t ∈ G.vertices) (hst : s ≠ t) :
    -- there is a maximum flow with values in (1/D)ℤ, together with a minimum s-t cut
    ∃ (flow : ℕ → ℝ) (X : Finset ℕ), FlowCutAnswer G s t flow X ∧ OptimalPair G s t X ∧
      ∀ i, ∃ n : ℤ, (D : ℝ) * flow i = n := by sorry

end ChenCapacityTerminals.Exact.Oracle

-- Prove2me | Theorems.hex_42.hex_38.Thm_ChenCapacityTerminals_Exact_Oracle_rooted_min_integral_flow
-- name    : ChenCapacityTerminals.Exact.Oracle.rooted_min_integral_flow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:31:07.013873+00:00
-- url     : https://prove2.me/theorems/4238bb86-b439-50e4-b4b5-212197413e13
-- title:
--   Integer capacities: the rooted minimum is the value of one integral fixed-pair flow
-- statement:
--   This is the integral form of the rooted reduction to fixed-pair flows used in Section 4 of the source. Theorem 1.1 assumes "nonnegative integer capacities", and every certified rooted minimum is the value of one fixed-pair maximum flow $\lambda=\min_{t\ne r}\lambda(r,t)$. Here that flow can be chosen integral.
--
--   Let $G$ be a valid loopless directed multigraph on $V$ with nonnegative integer capacities, let $r\in V$, and suppose $V\setminus\{r\}\neq\emptyset$. Write $c(u,v)$ for the total capacity from $u$ to $v$. Then there are a nonroot $t$, a function $g$ and a set $X$ such that:
--   1. $g$ is integer-valued, $0\le g(u,v)\le c(u,v)$, and $g$ conserves flow at every vertex of $V$ other than $r$ and $t$;
--   2. the net inflow of $g$ at $t$ equals $f(X)$;
--   3. $X$ is a minimum $r$-to-$t$ sink side and a rooted optimum, so
--   $$
--   f(X)=\lambda=\min_{\emptyset\ne Y\subseteq V\setminus\{r\}} f(Y);
--   $$
--   4. $f(X)$ is an integer.
--
--   **Formalization Note.** $c(u,v)$ is `weight G {u} {v}`, and optimality is `OptimalPair` and `OptimalRoot`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Theorem 1.1 hypotheses (nonnegative integer capacities) and Section 4 schedule (rooted value as a fixed-pair maximum flow); integrality theorem of maximum flows.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem rooted_min_integral_flow (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (hZ : ∀ e ∈ G.arcs, ∃ n : ℤ, e.capacity = n)
    (r : ℕ) (hr : r ∈ G.vertices) (hn : (G.vertices \ {r}).Nonempty) :
    -- with integer capacities, some nonroot t admits an integral r-to-t flow whose value is the
    -- rooted minimum, certified by a rooted optimal sink side X containing t
    ∃ t ∈ G.vertices \ {r}, ∃ (g : ℕ → ℕ → ℝ) (X : Finset ℕ),
      (∀ u v, ∃ n : ℤ, g u v = n) ∧
      (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight G {u} {v}) ∧
      (∀ v ∈ G.vertices, v ≠ r → v ≠ t →
        (G.vertices.sum fun u => g u v) - (G.vertices.sum fun w => g v w) = 0) ∧
      (G.vertices.sum fun u => g u t) - (G.vertices.sum fun w => g t w) = cut G X ∧
      OptimalPair G r t X ∧ OptimalRoot G r X ∧ (∃ n : ℤ, cut G X = n) := by sorry

end ChenCapacityTerminals.Exact.Oracle

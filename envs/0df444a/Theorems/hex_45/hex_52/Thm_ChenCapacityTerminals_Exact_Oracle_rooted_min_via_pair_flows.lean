-- Prove2me | Theorems.hex_45.hex_52.Thm_ChenCapacityTerminals_Exact_Oracle_rooted_min_via_pair_flows
-- name    : ChenCapacityTerminals.Exact.Oracle.rooted_min_via_pair_flows
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:34:01.451221+00:00
-- url     : https://prove2.me/theorems/4552c2c5-3c9b-5ebf-a9a4-ba8b89e180f3
-- title:
--   Rooted minimum cut from pair flows: $\lambda=\min_t\lambda(r,t)$, attained by one $r$-$t$ flow
-- statement:
--   This states that a rooted minimum cut is the cheapest of the pair cuts $r\to t$ over all nonroot terminals $t$. The paper uses this whenever all nonroots form the terminal list. In Corollary 4.2: "On success, use Theorem 3.2 with all nonroot vertices as the terminal list. If it reports any value below $U$, its cheapest reported cut is globally optimal for the rooted problem." The final step of the schedule similarly tests all remaining nonroot vertices.
--
--   Let $G$ be a valid loopless directed network on $V$ with root $r\in V$ and at least one nonroot vertex. Then:
--   1. an optimal rooted sink side exists: some nonempty $S\subseteq V\setminus\{r\}$ minimizes $f$ over all rooted sides;
--   2. some nonroot $t$ has a single maximum $r$-to-$t$ flow whose value equals $f(X)$ for a shore $X$. This $X$ is a minimum $r$-to-$t$ side and a rooted optimum, and every $r$-to-$s$ sink side, for every nonroot $s$, costs at least $f(X)$.
--
--   Hence
--   $$\lambda=\min_{t\in V\setminus\{r\}}\lambda(r,t),$$
--   and the minimum is computed by $|V|-1$ fixed-pair flows.
--
--   **Formalization Note.** Rooted and pair sides are the mission predicates `RootSide`, `PairSide`, `OptimalRoot` and `OptimalPair`. Flows on ordered pairs are bounded by `weight`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.2, proof of Corollary 4.2 ('use Theorem 3.2 with all nonroot vertices as the terminal list ... its cheapest reported cut is globally optimal for the rooted problem'); Section 4 schedule, final batch.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem rooted_min_via_pair_flows (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (r : ℕ) (hr : r ∈ G.vertices) (hn : (G.vertices \ {r}).Nonempty) :
    -- an optimal rooted sink side exists ...
    (∃ S, OptimalRoot G r S) ∧
    -- ... and testing all nonroots as terminals finds one: some single r-to-t flow has value
    -- λ and its shore is a rooted optimum, while every r-to-t value is at least λ
    ∃ t ∈ G.vertices \ {r}, ∃ (g : ℕ → ℕ → ℝ) (X : Finset ℕ),
      (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight G {u} {v}) ∧
      (∀ v ∈ G.vertices, v ≠ r → v ≠ t →
        (G.vertices.sum fun u => g u v) - (G.vertices.sum fun w => g v w) = 0) ∧
      (G.vertices.sum fun u => g u t) - (G.vertices.sum fun w => g t w) = cut G X ∧
      OptimalPair G r t X ∧ OptimalRoot G r X ∧
      ∀ s ∈ G.vertices \ {r}, ∀ Y, PairSide G r s Y → cut G X ≤ cut G Y := by sorry

end ChenCapacityTerminals.Exact.Oracle

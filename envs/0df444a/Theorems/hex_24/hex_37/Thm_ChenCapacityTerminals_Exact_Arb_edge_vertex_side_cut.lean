-- Prove2me | Theorems.hex_24.hex_37.Thm_ChenCapacityTerminals_Exact_Arb_edge_vertex_side_cut
-- name    : ChenCapacityTerminals.Exact.Arb.edge_vertex_side_cut
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:49:44.971941+00:00
-- url     : https://prove2.me/theorems/24370d97-302a-4237-ac58-e03a65104cb2
-- title:
--   Corollary 5.1: edge-vertices on the side of $E[U]$ minimize the assignment cut, value $c(E)-c(E[U])+q|U|$
-- statement:
--   This is the cut computation in the proof of Corollary 5.1 (weighted arboricity via the threshold test of Cen et al.).
--
--   Let $(V,E)$ be an undirected multigraph with edge weights $c_e\in\mathbb N$, and write $c(E)=\sum_{e\in E}c_e$. The assignment network for a threshold $q$ has three kinds of arcs:
--
--   1. an arc of capacity $c_e$ from the source to an edge-vertex $x_e$, for each edge $e$;
--   2. arcs of capacity $K>c(E)$ from $x_e$ to both endpoints of $e$;
--   3. an arc of capacity $q$ from each original vertex to the sink.
--
--   Fix the set of original vertices on the source side to be exactly $U\subseteq V$, and let $S\subseteq E$ be the set of edges whose edge-vertices lie on the source side. The cut value is
--   $$\mathrm{cut}(S)=\sum_{e\in E\setminus S}c_e+\sum_{e\in S}K\cdot\#\{\text{endpoints of }e\text{ outside }U\}+q|U| .$$
--   Let $E[U]$ be the set of edges with both endpoints in $U$. The theorem states
--   $$\mathrm{cut}(E[U])=c(E)-c(E[U])+q|U|\qquad\text{and}\qquad \mathrm{cut}(E[U])\le\mathrm{cut}(S)\ \text{ for every }S\subseteq E .$$
--
--   In words: placing each edge-vertex on the source side precisely when both endpoints belong to $U$ minimizes the cut value, and the minimum is $c(E)-c(E[U])+q|U|$. In the paper this gives the vertex set $U$ with $c(E[U])>q|U|$ whenever some source arc cannot be saturated.
--
--   **Formalization Note.** The edge set is a `Finset E` with an endpoint map `ends : E → V × V`. A crossing arc of capacity $K$ is counted once for each endpoint outside $U$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1, paragraph 'To test feasibility by a fixed-pair flow ... giving c(E) − c(E[U]) + q|U|'.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Arb

open Finset in
theorem edge_vertex_side_cut {V E : Type} [DecidableEq V] [DecidableEq E] (edges : Finset E) (ends : E → V × V)
    (c : E → ℕ) (U : Finset V) (q K : ℕ) (hK : edges.sum c < K) (S : Finset E) (hS : S ⊆ edges) :
    ((edges \ edges.filter (fun e => (ends e).1 ∈ U ∧ (ends e).2 ∈ U)).sum c +
        (edges.filter (fun e => (ends e).1 ∈ U ∧ (ends e).2 ∈ U)).sum
          (fun e => (if (ends e).1 ∈ U then 0 else K) + (if (ends e).2 ∈ U then 0 else K)) +
        q * U.card =
      edges.sum c - (edges.filter (fun e => (ends e).1 ∈ U ∧ (ends e).2 ∈ U)).sum c + q * U.card) ∧
    edges.sum c - (edges.filter (fun e => (ends e).1 ∈ U ∧ (ends e).2 ∈ U)).sum c + q * U.card ≤
      (edges \ S).sum c +
        S.sum (fun e => (if (ends e).1 ∈ U then 0 else K) + (if (ends e).2 ∈ U then 0 else K)) +
        q * U.card := by sorry

end ChenCapacityTerminals.Exact.Arb

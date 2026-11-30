-- Prove2me | Theorems.hex_2c.hex_ad.Thm_ChenCapacityTerminals_Exact_Arb_assignment_entering_capacity
-- name    : ChenCapacityTerminals.Exact.Arb.assignment_entering_capacity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:00:43.111485+00:00
-- url     : https://prove2.me/theorems/2cadc6c4-20d2-594f-8779-9e4ae17161ea
-- title:
--   Corollary 5.1: entering capacity $q|U|-c(E[U])$ in the directed assignment network
-- statement:
--   This is the entering-capacity identity in the proof of Corollary 5.1 (weighted arboricity), in the feasible case of the threshold test.
--
--   Let $(V,E)$ be an undirected multigraph with edge weights $c_e$. Suppose each edge $e=\{u,v\}$ has its weight split into shares assigned to its two endpoints, $s_e(u)+s_e(v)=c_e$. Let
--   $$a_v=\sum_{e\ni v}s_e(v)$$
--   be the total share assigned to $v$. Build the directed network that, for each edge $e=\{u,v\}$, contains an arc $u\to v$ of weight $s_e(v)$ and an arc $v\to u$ of weight $s_e(u)$ (each share is directed to its endpoint from the other endpoint), and that contains an arc $r\to v$ of weight $q-a_v$ for each vertex $v$.
--
--   For every vertex set $U$ excluding the root $r$, the total weight entering $U$ is
--   $$\sum_{v\in U}(q-a_v)+\sum_{\substack{e=\{u,v\}\\ u\notin U,\ v\in U}}s_e(v)=q|U|-c(E[U]),$$
--   where $E[U]$ is the set of edges with both endpoints in $U$.
--
--   The reason is that internal edges contribute their full weights to the assignments. A singleton has value $q$, so the rooted minimum cut is strictly less than $q$ exactly when some $U$ has $c(E[U])>q(|U|-1)$, that is, when the fractional arboricity exceeds $q$.
--
--   **Formalization Note.** Edges carry an ordered endpoint pair `ends e`, and `s1 e`, `s2 e` are the shares of the first and second endpoints. The identity is stated in $\mathbb R$ and needs neither nonnegativity nor looplessness.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1, paragraph 'If feasible, direct each assigned share to its endpoint from the other endpoint ... The entering capacity of a nonempty set U excluding r is now q|U| − c(E[U])'.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Arb

open Finset in
theorem assignment_entering_capacity {V E : Type} [DecidableEq V] (edges : Finset E) (ends : E → V × V)
    (c s1 s2 : E → ℝ) (hs : ∀ e ∈ edges, s1 e + s2 e = c e) (q : ℝ) (U : Finset V) :
    (U.sum fun v => q - edges.sum fun e =>
        (if (ends e).1 = v then s1 e else 0) + (if (ends e).2 = v then s2 e else 0)) +
      (edges.sum fun e => (if (ends e).1 ∉ U ∧ (ends e).2 ∈ U then s2 e else 0) +
        (if (ends e).2 ∉ U ∧ (ends e).1 ∈ U then s1 e else 0)) =
    q * U.card - (edges.filter fun e => (ends e).1 ∈ U ∧ (ends e).2 ∈ U).sum c := by sorry

end ChenCapacityTerminals.Exact.Arb

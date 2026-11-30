-- Prove2me | Theorems.hex_45.hex_e5.Thm_ChenCapacityTerminals_Exact_Parts_positive_support_size
-- name    : ChenCapacityTerminals.Exact.Parts.positive_support_size
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:07:51.042338+00:00
-- url     : https://prove2.me/theorems/45e54cac-3da7-51e2-8569-5f3f33cccdf3
-- title:
--   No zero rooted cut implies $m\ge n-1$ for the coalesced positive support
-- statement:
--   This is the normalization $m\ge n-1$ in Section 1 of the source: "For the table, $m$ counts arcs after parallel arcs are coalesced and $m\ge n-1$ ... An initial reachability test handles zero rooted cuts." Section 2 adds: "Discard loops and zero-capacity arcs, merge parallel arcs with the same ordered endpoints."
--
--   Let $G$ be a directed network on a vertex set $V$ of $n$ vertices, with root $r\in V$, and suppose every rooted sink side has positive capacity:
--   $$
--   f(X)>0\qquad\text{for every }\emptyset\ne X\subseteq V\setminus\{r\}.
--   $$
--   This is the situation after the initial reachability test, which stops whenever a zero rooted cut exists. Let $S$ be the coalesced positive support, i.e. the set of distinct ordered endpoint pairs $(u,v)$ of arcs of positive capacity. Then:
--   1. every nonroot vertex $v$ is the head of a support pair $(u,v)$ with $u\in V$ and $u\ne v$;
--   2. the coalesced arc count satisfies
--   $$
--   |S|\ge n-1,
--   $$
--   and in particular the number of arc records is at least $n-1$.
--
--   So $m=\Omega(n)$ is automatic once zero rooted cuts are excluded, which is why $(m+n)$ and $m$ are interchangeable in the paper's bounds.
--
--   **Formalization Note.** $S$ is the `toFinset` of the endpoint pairs of the arcs with positive capacity. No validity hypothesis is needed.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 1, remark under the table (p. 1): 'm counts arcs after parallel arcs are coalesced and m >= n - 1 ... An initial reachability test handles zero rooted cuts'; Section 2 ('merge parallel arcs with the same ordered endpoints').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Parts

theorem positive_support_size (G : Network) (r : ℕ) (hr : r ∈ G.vertices)
    -- no zero rooted cut (what the initial reachability test certifies)
    (hpos : ∀ X, RootSide G r X → 0 < cut G X) :
    -- the coalesced positive support: distinct ordered endpoint pairs of positive arcs
    let S : Finset (ℕ × ℕ) :=
      ((G.arcs.filter fun e => decide (0 < e.capacity)).map fun e => (e.tail, e.head)).toFinset
    -- every nonroot vertex is the head of a positive support arc from another vertex ...
    (∀ v ∈ G.vertices, v ≠ r → ∃ u ∈ G.vertices, u ≠ v ∧ (u, v) ∈ S) ∧
    -- ... hence the coalesced arc count satisfies m ≥ n - 1
    G.vertices.card - 1 ≤ S.card ∧ G.vertices.card - 1 ≤ G.arcs.length := by sorry

end ChenCapacityTerminals.Exact.Parts

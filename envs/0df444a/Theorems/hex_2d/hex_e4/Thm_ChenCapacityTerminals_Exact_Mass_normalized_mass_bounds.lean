-- Prove2me | Theorems.hex_2d.hex_e4.Thm_ChenCapacityTerminals_Exact_Mass_normalized_mass_bounds
-- name    : ChenCapacityTerminals.Exact.Mass.normalized_mass_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:49:16.621418+00:00
-- url     : https://prove2.me/theorems/2de48282-5385-5581-b571-3a92485d1f03
-- title:
--   Section 4.1: total mass $\le 3n$ and $s(H)\le 1+a(B)$ for the masses $a(v)=1+\lceil n\deg^-(v)/M\rceil$
-- statement:
--   These are the two counting facts behind the normalized masses of Section 4.1 (packing joint oracle calls).
--
--   Let $V$ be the vertex set of a digraph with $n=|V|\ge 1$ vertices and root $r\in V$. Let $\deg^-(v)$ be the indegree, with $\sum_{v\in V}\deg^-(v)\le m$, and put $M=m+n$. Give each vertex the mass
--   $$a(r)=1,\qquad a(v)=1+\left\lceil\frac{n\deg^-(v)}{M}\right\rceil\quad(v\ne r).$$
--
--   1. **Total mass.** The total mass is at most $3n$:
--   $$\sum_{v\in V}a(v)\le 3n .$$
--   2. **Size of a restriction.** Let $B\subseteq V\setminus\{r\}$, and let $e\le\sum_{v\in B}\deg^-(v)$ be the number of arcs of the restriction to $B$, counted by heads. Then the vertex count of the restriction (including the root) plus the scaled arc count is at most $1+a(B)$:
--   $$(|B|+1)+\frac nM\,e\le 1+\sum_{v\in B}a(v).$$
--
--   In the paper, part 2 replaces $1+b(B)$ in the depth charge. As a result the normalized size $s(H)=|V(H)|+(n/M)|E(H)|$ of each query is controlled by masses whose total is $O(n)$.
--
--   **Formalization Note.** The ceiling is `Nat.ceil` of a real quotient. The arc count $e$ is abstracted as any natural number bounded by the indegree sum over $B$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1 (packing joint oracle calls), paragraph 'Write M = m + n and give each nonroot mass a(v) = 1 + ⌈n deg⁻(v)/M⌉ ... Total mass is at most 3n ... at most 1 + a(B)'.

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Mass

open Finset in
theorem normalized_mass_bounds {α : Type} [DecidableEq α] (V : Finset α) (r : α) (deg : α → ℕ) (m : ℕ)
    (hdeg : V.sum deg ≤ m) (hn : 1 ≤ V.card) :
    ((V.sum fun v => if v = r then 1 else 1 + ⌈(V.card * deg v : ℝ) / (m + V.card)⌉₊ : ℕ) : ℝ)
        ≤ 3 * V.card ∧
    ∀ (B : Finset α) (e : ℕ), B ⊆ V → r ∉ B → e ≤ B.sum deg →
      ((B.card + 1 : ℕ) : ℝ) + (V.card / (m + V.card) : ℝ) * e ≤
        1 + ((B.sum fun v => if v = r then 1 else 1 + ⌈(V.card * deg v : ℝ) / (m + V.card)⌉₊ : ℕ) : ℝ) := by sorry

end ChenCapacityTerminals.Exact.Mass

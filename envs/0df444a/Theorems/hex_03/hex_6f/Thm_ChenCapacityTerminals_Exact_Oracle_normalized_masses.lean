-- Prove2me | Theorems.hex_03.hex_6f.Thm_ChenCapacityTerminals_Exact_Oracle_normalized_masses
-- name    : ChenCapacityTerminals.Exact.Oracle.normalized_masses
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:01:03.955475+00:00
-- url     : https://prove2.me/theorems/036f33f8-350b-5ecf-99f8-86d06844c59c
-- title:
--   Section 4.1: normalized masses $1+\lceil n\deg^-(v)/M\rceil$ total $\le 3n$ and dominate scaled size
-- statement:
--   These are the mass facts of Section 4.1 (counting full-size oracle calls).
--
--   Let the graph have $n$ vertices including the root $r$, let $\deg^-(v)$ be the indegrees, $m=\sum_v\deg^-(v)$, and $M=m+n$. Give each nonroot the normalized mass
--   $$a(v)=1+\Bigl\lceil\frac{n\,\deg^-(v)}{M}\Bigr\rceil ,$$
--   and set $a(r)=1$. Then:
--
--   1. the total mass is at most $3n$;
--   2. for every set $B$ of nonroots, its vertex count plus its scaled arc count, with arcs counted at their heads, is at most its mass:
--   $$|B|+\frac nM\sum_{v\in B}\deg^-(v)\le a(B);$$
--   3. every temporary sink arc costs $n/M\le1$.
--
--   In a restriction to $B$, the network measure $s(H)=|V(H)|+(n/M)|E(H)|$ is therefore at most $1+a(B)$, which replaces $1+b(B)$ in the depth charge of Theorem 3.2.
--
--   In the paper: "give each nonroot mass $a(v)=1+\lceil n\deg^-(v)/M\rceil$, with $a(r)=1$. Total mass is at most $3n$ … In a restriction to $B$ the vertex count plus the scaled arc count is at most $1+a(B)$, by summing over heads in the original orientation … every temporary sink arc costs $n/M\le1$."
--
--   **Formalization Note.** The vertex set is a `Fintype` with $n\ge1$ elements, and $m$ is the sum of the indegree function `deg`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1 (Counting full-size oracle calls), second paragraph: masses a(v) = 1 + ⌈n deg⁻(v)/M⌉, total ≤ 3n, s(H) = |V(H)| + (n/M)|E(H)| ≤ 1 + a(B), sink arc cost n/M ≤ 1.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Oracle

open Finset in
theorem normalized_masses {V : Type} [Fintype V] [DecidableEq V] (r : V) (deg : V → ℕ)
    (hn : 1 ≤ Fintype.card V) :
    let n : ℕ := Fintype.card V
    let M : ℕ := (univ.sum deg) + n
    let a : V → ℕ := fun v => if v = r then 1 else 1 + ⌈(n : ℝ) * deg v / M⌉₊
    -- total normalized mass is at most 3n
    (univ.sum a ≤ 3 * n) ∧
    -- a restriction to B: vertex count plus scaled arc count (arcs counted at their heads)
    (∀ B : Finset V, r ∉ B →
      (B.card : ℝ) + (n : ℝ) / M * (B.sum fun v => (deg v : ℝ)) ≤ (B.sum a : ℕ)) ∧
    -- every temporary sink arc costs n / M ≤ 1
    (n : ℝ) / M ≤ 1 := by sorry

end ChenCapacityTerminals.Exact.Oracle

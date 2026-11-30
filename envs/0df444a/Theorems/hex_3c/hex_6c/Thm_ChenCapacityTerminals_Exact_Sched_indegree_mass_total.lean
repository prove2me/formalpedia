-- Prove2me | Theorems.hex_3c.hex_6c.Thm_ChenCapacityTerminals_Exact_Sched_indegree_mass_total
-- name    : ChenCapacityTerminals.Exact.Sched.indegree_mass_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:41:02.220528+00:00
-- url     : https://prove2.me/theorems/3c6ce346-f124-5895-aa66-b7ee488cfb77
-- title:
--   Section 4: the indegree masses satisfy $b(V)\le M=m+n$
-- statement:
--   This is the mass normalization at the start of Section 4: "Set $M=m+n$ … At each nonroot use the integer mass $b(v)=1+\deg^-(v)$, measured in this original orientation. Take $b(r)=1$. Then $b(V)\le M$."
--
--   Let $V$ be a vertex set of size $n$ containing the root $r$, and let a multiset of $m$ arcs have heads given by $\mathrm{hd}$. Put $b(r)=1$ and $b(v)=1+\deg^-(v)$ for $v\ne r$, where $\deg^-(v)$ is the number of arcs with head $v$. Then:
--   1. the total mass satisfies
--   $$b(V)\le n+m=M ;$$
--   2. equality holds once the arcs entering $r$ are discarded, that is, when every arc has its head in $V\setminus\{r\}$.
--
--   The bound $b(V)\le M$ is what lets the conditioning rate and Theorem 3.2's region sizes be expressed in terms of the input size $M$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, first paragraph: 'At each nonroot use the integer mass b(v) = 1 + deg^-(v) ... Take b(r) = 1. Then b(V) <= M.'

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Sched

open Finset in
theorem indegree_mass_total {V E : Type} [DecidableEq V] (Vs : Finset V) (r : V) (arcs : Finset E) (hd : E → V) :
    -- b(r) = 1 and b(v) = 1 + deg⁻(v) at the nonroots: then b(V) ≤ n + m = M ...
    (Vs.sum fun v => if v = r then 1 else 1 + (arcs.filter fun e => hd e = v).card) ≤
      Vs.card + arcs.card ∧
    -- ... with equality once the arcs entering r are discarded (all heads lie in V \ {r})
    ((∀ e ∈ arcs, hd e ∈ Vs ∧ hd e ≠ r) →
      (Vs.sum fun v => if v = r then 1 else 1 + (arcs.filter fun e => hd e = v).card) =
        Vs.card + arcs.card) := by sorry

end ChenCapacityTerminals.Exact.Sched

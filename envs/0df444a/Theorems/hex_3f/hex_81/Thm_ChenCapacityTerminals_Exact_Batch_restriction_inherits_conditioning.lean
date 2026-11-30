-- Prove2me | Theorems.hex_3f.hex_81.Thm_ChenCapacityTerminals_Exact_Batch_restriction_inherits_conditioning
-- name    : ChenCapacityTerminals.Exact.Batch.restriction_inherits_conditioning
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:49:33.293141+00:00
-- url     : https://prove2.me/theorems/3f81ca4d-e029-5c02-ac3a-df534172df31
-- title:
--   Section 3: the restriction $D|C$ inherits conditioning (3) and has size $\le 1+b(C)$
-- statement:
--   This is the inheritance claim of Section 3: "For a region $C$ of nonroots, let $D|C$ be the graph obtained by identifying its exterior to $q$ and dropping all loops and arcs into $q$. A subset of $C$ has exactly its old entering capacity … Consequently $D|C$ has size at most $1+b(C)$, counting vertices and arcs, and inherits (3)."
--
--   Let $D$ have arcs $e$ from $\mathrm{tl}(e)$ to $\mathrm{hd}(e)$ with capacities $c(e)$, nonroot set $N$, and integer masses $b(v)\ge1+\deg^-(v)$ on a region $C\subseteq N$ with $q\notin C$. Suppose $D$ is conditioned at rate $\eta$:
--   $$\eta\,b(X)\le f_D(X)\qquad\text{for all }X\subseteq N .$$
--   The restriction $D|C$ keeps the arcs with heads in $C$ and redirects their tails outside $C$ to $q$. Then:
--   1. $\eta\,b(X)\le f_{D|C}(X)$ for every $X\subseteq C$, so $D|C$ is conditioned at the same rate;
--   2. $|C|+1+\#\{\text{arcs of }D|C\}\le 1+b(C)$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, paragraph before Lemma 3.1: 'A subset of C has exactly its old entering capacity ... Consequently D|C has size at most 1 + b(C), counting vertices and arcs, and inherits (3).'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Batch

open Finset in
theorem restriction_inherits_conditioning {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (q : V) (C N : Finset V) (hq : q ∉ C) (hCN : C ⊆ N) (b : V → ℕ)
    (hb : ∀ v ∈ C, 1 + (arcs.filter fun e => hd e = v).card ≤ b v) (η : ℝ)
    -- D is conditioned at rate η for the mass b
    (hcond : ∀ X ⊆ N, η * (X.sum fun v => (b v : ℝ)) ≤
      arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) :
    -- the restriction D|C (arcs with heads in C, external tails redirected to q) is conditioned
    -- at the same rate for the surviving masses ...
    (∀ X ⊆ C, η * (X.sum fun v => (b v : ℝ)) ≤
      (arcs.filter fun e => hd e ∈ C).sum fun e =>
        if (if tl e ∈ C then tl e else q) ∉ X ∧ hd e ∈ X then c e else 0) ∧
    -- ... and has size at most 1 + b(C)
    C.card + 1 + (arcs.filter fun e => hd e ∈ C).card ≤ 1 + ∑ v ∈ C, b v := by sorry

end ChenCapacityTerminals.Exact.Batch

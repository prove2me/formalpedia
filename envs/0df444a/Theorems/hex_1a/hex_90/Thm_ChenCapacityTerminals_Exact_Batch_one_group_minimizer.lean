-- Prove2me | Theorems.hex_1a.hex_90.Thm_ChenCapacityTerminals_Exact_Batch_one_group_minimizer
-- name    : ChenCapacityTerminals.Exact.Batch.one_group_minimizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:40:40.195483+00:00
-- url     : https://prove2.me/theorems/1a900215-130c-5cf9-abfe-d9fcb2003a9b
-- title:
--   Lemma 3.1: the minimizer of $f(X)-U|J\cap X|$ certifies, localizes and is small
-- statement:
--   This is Lemma 3.1 (one group of terminals) in full, stated in an explicit arc model.
--
--   Let $D$ have arcs $e$ with tail $\mathrm{tl}(e)$, head $\mathrm{hd}(e)$ and nonnegative capacity $c(e)$, and let $N$ be the set of nonroot vertices. For $X\subseteq N$ write
--   $$f(X)=\sum_{e:\ \mathrm{tl}(e)\notin X,\ \mathrm{hd}(e)\in X}c(e)$$
--   for the entering capacity. Fix a group $J$ of terminals and a threshold $U>0$, and let $B\subseteq N$ minimize $f(X)-U|J\cap X|$ over all $X\subseteq N$ (the empty set included). Then:
--
--   1. for every $t\in J\setminus B$ and every rooted sink side $S\subseteq N$ with $t\in S$, $f(S)\ge U$; that is, $t$ has minimum-cut value at least $U$;
--   2. for every $t\in J\cap B$ and every $S\subseteq N$ with $t\in S$, the set $S\cap B\subseteq B$ still contains $t$ and $f(S\cap B)\le f(S)$; in particular a minimum sink side of $t$ inside $B$ exists;
--   3. $f(B)\le U|J\cap B|$; and if $D$ is conditioned at rate $\eta>0$ for a mass $b$, i.e. $f(X)\ge\eta\,b(X)$ for all $X\subseteq N$, then
--   $$b(B)\le\frac U\eta\,|J\cap B| .$$
--
--   This lemma drives the recursion of Theorem 3.2: the first claim certifies $J\setminus B$, the second lets the recursion continue inside the restriction to $B$, and the third bounds the size of that restriction.
--
--   **Formalization Note.** Sink sides are finite sets of nonroot vertices; the minimizer property is a hypothesis quantified over all $X\subseteq N$. The flow computation that finds $B$ is not part of the statement.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, Lemma 3.1 (One group of terminals, following [Qua26]), claims 1-3, and its proof including Eq. (4).

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Batch

open Finset in
theorem one_group_minimizer {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (N : Finset V) (U : ℝ) (hU : 0 < U) (J B : Finset V) (hBN : B ⊆ N)
    (hB : ∀ X : Finset V, X ⊆ N →
      (arcs.sum fun e => if tl e ∉ B ∧ hd e ∈ B then c e else 0) - U * (J ∩ B).card ≤
      (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) - U * (J ∩ X).card) :
    (∀ t ∈ J, t ∉ B → ∀ S : Finset V, S ⊆ N → t ∈ S →
      U ≤ arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0) ∧
    (∀ t ∈ J, t ∈ B → ∀ S : Finset V, S ⊆ N → t ∈ S →
      t ∈ S ∩ B ∧ S ∩ B ⊆ B ∧
      (arcs.sum fun e => if tl e ∉ S ∩ B ∧ hd e ∈ S ∩ B then c e else 0) ≤
        arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0) ∧
    (arcs.sum fun e => if tl e ∉ B ∧ hd e ∈ B then c e else 0) ≤ U * (J ∩ B).card ∧
    ∀ (b : V → ℝ) (η : ℝ), 0 < η →
      (∀ X : Finset V, X ⊆ N →
        η * X.sum b ≤ arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) →
      B.sum b ≤ U / η * (J ∩ B).card := by sorry

end ChenCapacityTerminals.Exact.Batch

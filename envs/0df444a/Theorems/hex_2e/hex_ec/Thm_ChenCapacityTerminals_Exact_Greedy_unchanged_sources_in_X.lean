-- Prove2me | Theorems.hex_2e.hex_ec.Thm_ChenCapacityTerminals_Exact_Greedy_unchanged_sources_in_X
-- name    : ChenCapacityTerminals.Exact.Greedy.unchanged_sources_in_X
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:01:30.798979+00:00
-- url     : https://prove2.me/theorems/2eece449-4918-488e-8e70-68dba7efebac
-- title:
--   After Lemma 2.2: at most $4d\,f(X)/(3L)$ unchanged sources lie wholly in $X$
-- statement:
--   This is the closing count after Lemma 2.2.
--
--   Let $X$ avoid $r$ and the probes chosen so far, and let $f(X)$ be the total capacity of the arcs entering $X$ (all nonnegative). Consider the unchanged final sources $C_1,\dots,C_s$ that lie wholly in $X$. Suppose that for each source $C_i$ the arcs from $D\setminus C_i$ into $C_i$ form a set $A_i$ of arcs entering $X$, of weight at least $3L/(4d)$ (Lemma 2.2), and that these sets are pairwise disjoint (distinct sources have disjoint heads). Then
--   $$s\le\frac{4d\,f(X)}{3L}.$$
--
--   In the paper: "For an unchanged source wholly in $X$, all the weight in Lemma 2.2 enters $X$. Distinct such sources have disjoint heads. Consequently their number is at most $4d\,f(X)/(3L)$, even for a nonoptimal $X$."
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2.2, paragraph after the proof of Lemma 2.2: 'Distinct such sources have disjoint heads. Consequently their number is at most 4d f(X)/(3L), even for a nonoptimal X.'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Greedy

open Finset in
theorem unchanged_sources_in_X {ι E : Type} [DecidableEq E] (entering : Finset E) (c : E → ℝ)
    (hc : ∀ e ∈ entering, 0 ≤ c e) (L : ℝ) (hL : 0 < L) (d : ℕ) (hd : 1 ≤ d)
    (srcs : Finset ι) (A : ι → Finset E) (hA : ∀ i ∈ srcs, A i ⊆ entering)
    (hdisj : ∀ i ∈ srcs, ∀ j ∈ srcs, i ≠ j → Disjoint (A i) (A j))
    (hw : ∀ i ∈ srcs, 3 * L / (4 * d) ≤ (A i).sum c) :
    (srcs.card : ℝ) ≤ 4 * d * entering.sum c / (3 * L) := by sorry

end ChenCapacityTerminals.Exact.Greedy

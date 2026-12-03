-- Prove2me | Theorems.hex_06.hex_d0.Thm_almost_nav_claim1_half_small_ownership
-- name    : almost_nav_claim1_half_small_ownership
-- status  : Proved
-- author  : @avi
-- created : 2026-12-02T19:30:34.481738+00:00
-- url     : https://prove2.me/theorems/06d07532-2c6a-594b-9c81-0c7750a1d276
-- title:
--   Claim 1: half of a block owns at most $2n/|S|$ points
-- statement:
--   Let $P$ be a set of $n$ points with any real-valued function $d$, and let $S \subseteq P$. For $v\in S$ let $U_{S,v}$ be the set of points for which $v$ is the unique closest element of $S$. Then at least half of the points of $S$ own few points:
--
--   $$|S| \;\le\; 2\,\Bigl|\Bigl\{ v \in S : |U_{S,v}| \le \tfrac{2n}{|S|} \Bigr\}\Bigr|.$$
--
--   This is the averaging step behind the clique-peeling construction of sparse almost navigable graphs.
--
--   **Formalization Note** Ownership is by strict unique minimum, so the sets $U_{S,v}$ are pairwise disjoint but need not cover $P$; the statement holds for every function $d$.
-- source:
--   Avi & Musco (2026), Almost Navigable Graphs, https://arxiv.org/abs/2607.14564, Section 2.1, Claim 1

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability

theorem almost_nav_claim1_half_small_ownership {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (S : Finset V) :
    S.card ≤ 2 * (S.filter fun v =>
      ((ownedBy d S v).card : ℝ) ≤ 2 * (Fintype.card V : ℝ) / S.card).card := by
  sorry

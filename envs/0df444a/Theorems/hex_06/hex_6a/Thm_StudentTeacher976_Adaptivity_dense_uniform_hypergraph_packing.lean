-- Prove2me | Theorems.hex_06.hex_6a.Thm_StudentTeacher976_Adaptivity_dense_uniform_hypergraph_packing
-- name    : StudentTeacher976.Adaptivity.dense_uniform_hypergraph_packing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T08:30:20.620133+00:00
-- url     : https://prove2.me/theorems/066a8004-dca4-5237-a047-1bd671d1c957
-- title:
--   A disjoint packing from strict half-density of uniform subsets
-- statement:
--   Let $U$ be a finite set with $N=|U|$, let $1\le k\le N$, and let $a$ be a nonnegative integer. Let $H$ be the family of $k$-element subsets of $U$ satisfying a chosen property. If
--
--   $$\binom Nk<2|H|,\qquad 2k^2a\le N,$$
--
--   then there is a pairwise disjoint subfamily $\mathcal F\subseteq H$ such that
--
--   $$a\le|\mathcal F|.$$
--
--   This finite uniform-hypergraph packing estimate is the counting step used to turn full-teacher-run density into quantitative disjoint packings. It is independent of words, witnesses, oracle machines and the hardness assumption.
-- source:
--   Derived uniform-hypergraph counting lemma for Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21, good-pair incidence averaging and its quantitative full-run packing extension. Uses the existing Prove2Me HSElemKernel.packing_eq_1, theorem b964cb12-790a-48ac-a683-e9ed1bf0c78e, for packing versus a small hitting set; elementary binomial incidence counts complete the density estimate.

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Pairwise
set_option autoImplicit false
open scoped Classical

theorem StudentTeacher976.Adaptivity.dense_uniform_hypergraph_packing {α : Type*} [DecidableEq α] (U : Finset α) (k a : ℕ)
    (hk : 0 < k) (hku : k ≤ U.card) (bad : Finset α → Prop) [DecidablePred bad]
    (hdense : U.card.choose k < 2*((U.powersetCard k).filter bad).card)
    (hsize : 2*k^2*a ≤ U.card) :
    ∃ F : Finset (Finset α), (F : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ V ∈ F, V ⊆ U ∧ V.card = k ∧ bad V) ∧ a ≤ F.card := by sorry

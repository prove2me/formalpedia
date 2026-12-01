-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.tsumTruncationSplitV3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:49:35.307718+00:00
-- url     : https://prove2.me/submissions/e92ec382-ed29-4a67-98d3-5d1effb93eaa

import Mathlib
open Filter Topology Set
set_option autoImplicit false

theorem solution (D : Nat → Real) (c : Real) (p : Nat → Prop) [DecidablePred p]
    (hsumm : Summable D) :
    (c * ∑' i, D i) = (c * ∑' i, if p i then D i else 0) + (c * ∑' i, if p i then (0:Real) else D i) := by
  let s : Set Nat := {i | p i}
  let t : Set Nat := {i | ¬ p i}
  have hs_s : Summable (s.indicator D) := hsumm.indicator s
  have hs_t : Summable (t.indicator D) := hsumm.indicator t
  have hDeq : ∀ i, D i = s.indicator D i + t.indicator D i := by
    intro i
    by_cases h : p i
    · have hm : i ∈ s := h
      have hmt : i ∉ t := by simp [t, h]
      simp [Set.indicator_of_mem hm, Set.indicator_of_notMem hmt, h]
    · have hm : i ∉ s := h
      have hmt : i ∈ t := h
      simp [Set.indicator_of_notMem hm, Set.indicator_of_mem hmt, h]
  have htsum : (∑' i, D i) = (∑' i, s.indicator D i) + (∑' i, t.indicator D i) := by
    have h1 : (∑' i, D i) = (∑' i, (s.indicator D i + t.indicator D i)) := tsum_congr hDeq
    rw [h1, hs_s.tsum_add hs_t]
  have hind_s : (∑' i, s.indicator D i) = (∑' i, if p i then D i else 0) := by
    apply tsum_congr
    intro i
    by_cases h : p i
    · have hm : i ∈ s := h
      simp [Set.indicator_of_mem hm, h]
    · have hm : i ∉ s := h
      simp [Set.indicator_of_notMem hm, h]
  have hind_t : (∑' i, t.indicator D i) = (∑' i, if p i then (0:Real) else D i) := by
    apply tsum_congr
    intro i
    by_cases h : p i
    · have hmt : i ∉ t := by simp [t, h]
      simp [Set.indicator_of_notMem hmt, h]
    · have hmt : i ∈ t := h
      simp [Set.indicator_of_mem hmt, h]
  rw [htsum, hind_s, hind_t, mul_add]

-- Prove2me | solution 1 for Kyprianou.Ch05.countableHitClockAttainOrNearZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:33:20.427059+00:00
-- url     : https://prove2.me/submissions/2da9b58b-c5d8-40cb-94d8-840f620d7bb1

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Data.ENNReal.Operations
import Theorems.hex_f9.hex_96.Thm_Kyprianou_Ch05_countablePositiveHitClockNearV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Right continuity places a finite countable hitting clock in the
closure of the levels. Nonattainment can only occur at the limit zero. -/
theorem solution
    (f : ℝ≥0 → ℝ) (y : ℕ → ℝ) (s : ℝ≥0)
    (hy : Tendsto y atTop (nhds 0))
    (hf : ContinuousWithinAt f (Ici s) s)
    (hs : (⨅ j : ℕ, sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
      {t | 0 < t ∧ f t = y j})) = (s : WithTop ℝ≥0)) :
    (∃ j, f s = y j) ∨
      (f s = 0 ∧ ∀ ε : ℝ≥0, 0 < ε → ∃ j : ℕ, ∃ u : ℝ≥0,
        0 < u ∧ u < ε ∧ f (s + u) = y j) := by
  obtain ⟨_, hnear⟩ := Kyprianou.Ch05.countablePositiveHitClockNearV1 f y s hs
  have hc : IsClosed (insert 0 (range y)) := hy.isCompact_insert_range.isClosed
  have hmem : f s ∈ closure (range y) := by
    apply Metric.mem_closure_range_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp hf ε hε
    let r := Real.toNNReal δ
    obtain ⟨j,t,_,ht,hlt,hval⟩ := hnear r (Real.toNNReal_pos.mpr hδ)
    have hdist : dist t s < δ := by
      have ht' : (s : ℝ) ≤ t := by exact_mod_cast ht
      have hlt' : (t : ℝ) < s + r := by exact_mod_cast hlt
      have hr : (r : ℝ) = δ := Real.coe_toNNReal _ hδ.le
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht')]
      linarith
    refine ⟨j, ?_⟩
    rw [← hval, dist_comm]
    exact hd ht hdist
  have hmem' := closure_minimal (subset_insert 0 (range y)) hc hmem
  by_cases h : ∃ j, f s = y j
  · exact Or.inl h
  · right
    have hz : f s = 0 := by
      rcases mem_insert_iff.mp hmem' with hz | ⟨j,hj⟩
      · exact hz
      · exact (h ⟨j,hj.symm⟩).elim
    refine ⟨hz, ?_⟩
    intro ε hε
    obtain ⟨j,t,_,ht,hlt,hval⟩ := hnear ε hε
    have hst : s < t := lt_of_le_of_ne ht (fun he => h ⟨j,he ▸ hval⟩)
    refine ⟨j,t-s,tsub_pos_of_lt hst,?_,?_⟩
    · exact (tsub_lt_iff_right ht).mpr (by simpa [add_comm] using hlt)
    · rw [add_comm, tsub_add_cancel_of_le ht]
      exact hval

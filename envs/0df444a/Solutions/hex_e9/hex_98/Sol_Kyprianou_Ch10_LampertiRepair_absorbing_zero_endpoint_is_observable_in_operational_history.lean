-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.absorbing_zero_endpoint_is_observable_in_operational_history
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:50:19.846743+00:00
-- url     : https://prove2.me/submissions/52994e2b-9fba-4bde-ae82-da0e7a6e2db3

import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 m) (H : ℝ≥0 → Ω → ℝ≥0∞)
    (had : ∀ s, Measurable[F s] (H s))
    (L : Ω → ℝ≥0∞)
    (hL : ∀ s w, H s w = 0 ↔ L w ≤ (s : ℝ≥0∞)) (a : ℝ≥0) :
    MeasurableSet[F a] {w | L w < (a : ℝ≥0∞)} ∧
      MeasurableSet[F a] {w | (a : ℝ≥0∞) ≤ L w} ∧
      MeasurableSet[F a] {w | L w ≤ (a : ℝ≥0∞)} := by
  let r (q : ℚ) : ℝ≥0 := Real.toNNReal q
  let E (q : ℚ) := if r q < a then {w | H (r q) w = 0} else ∅
  have hm (q : ℚ) : MeasurableSet[F a] (E q) := by
    by_cases h : r q < a
    · simp only [E, h, if_pos]
      exact F.mono h.le _ (had (r q) (measurableSet_singleton 0))
    · simp [E,h]
  have he : {w | L w < (a : ℝ≥0∞)} = ⋃ q : ℚ, E q := by
    ext w
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro h
      obtain ⟨q,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
      have ha : r q < a := ENNReal.coe_lt_coe.mp h₂
      exact ⟨q,by simp [E,ha,(hL (r q) w).mpr h₁.le]⟩
    · rintro ⟨q,hq⟩
      by_cases ha : r q < a
      · have hz : H (r q) w = 0 := by simpa [E,ha] using hq
        exact ((hL (r q) w).mp hz).trans_lt (ENNReal.coe_lt_coe.mpr ha)
      · simp [E,ha] at hq
  have hh : MeasurableSet[F a] {w | L w < (a : ℝ≥0∞)} := he ▸ MeasurableSet.iUnion hm
  refine ⟨hh,?_,?_⟩
  · convert hh.compl using 1
    ext w
    simp
  · convert had a (measurableSet_singleton 0) using 1
    ext w
    exact (hL a w).symm

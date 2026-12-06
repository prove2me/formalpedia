-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.compactAndDriftPathBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:36:47.541343+00:00
-- url     : https://prove2.me/submissions/445c4803-1684-4765-adae-4a70a5dc0800

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Tactic.Linarith

open Set Filter Bornology
open scoped NNReal Topology
set_option autoImplicit false

/-- Càdlàg paths have bounded compact-horizon extrema. Positive drift
to infinity bounds the full path from below, and negative drift to
minus infinity bounds the full path from above. -/
theorem solution (f : ℝ≥0 → ℝ)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hL : ∀ t, ∃ l : ℝ, Tendsto f (𝓝[Iio t] t) (𝓝 l)) :
    (∀ T : ℝ≥0, BddBelow (f '' Icc 0 T) ∧ BddAbove (f '' Icc 0 T)) ∧
      (Tendsto f atTop atTop → BddBelow (range f)) ∧
      (Tendsto f atTop atBot → BddAbove (range f)) := by
  have hLoc (t : ℝ≥0) : ∃ s ∈ 𝓝 t, IsBounded (f '' s) := by
    obtain ⟨l,hl⟩ := hL t
    let C := max ‖f t‖ ‖l‖ + 1
    have hft : ‖f t‖ < C := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hfl : ‖l‖ < C := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have hO : IsOpen {y : ℝ | ‖y‖ < C} := isOpen_lt continuous_norm continuous_const
    let s := f ⁻¹' {y : ℝ | ‖y‖ < C}
    have hr : s ∈ 𝓝[Ici t] t := (hR t) (hO.mem_nhds hft)
    have hl' : s ∈ 𝓝[Iio t] t := hl (hO.mem_nhds hfl)
    have hUniv : Ici t ∪ Iio t = univ := by
      rw [← compl_Ici, union_compl_self]
    refine ⟨s, ?_, (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := C)).subset ?_⟩
    · rw [← nhdsWithin_univ, ← hUniv, nhdsWithin_union]
      exact ⟨hr,hl'⟩
    · rintro y ⟨r,hr,rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt (show ‖f r‖ < C from hr)
  have hFin (T : ℝ≥0) : BddBelow (f '' Icc 0 T) ∧ BddAbove (f '' Icc 0 T) := by
    have hB := isBounded_image_of_isLocallyBounded_of_isCompact
      (s := Icc (0 : ℝ≥0) T) isCompact_Icc hLoc
    obtain ⟨C,hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hB
    have hAbs (r : ℝ) (hr : r ∈ f '' Icc 0 T) : |r| ≤ C := by
      have h := hC hr
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using h
    exact ⟨⟨-C,fun r hr => (abs_le.mp (hAbs r hr)).1⟩,
      ⟨C,fun r hr => (abs_le.mp (hAbs r hr)).2⟩⟩
  refine ⟨hFin,?_,?_⟩
  · intro hUp
    obtain ⟨T,hT⟩ := (tendsto_atTop_atTop.mp hUp) 0
    obtain ⟨C,hC⟩ := (hFin T).1
    refine ⟨min 0 C,?_⟩
    rintro _ ⟨t,rfl⟩
    rcases le_total t T with ht | ht
    · exact (min_le_right _ _).trans (hC ⟨t,⟨zero_le,ht⟩,rfl⟩)
    · exact (min_le_left _ _).trans (hT t ht)
  · intro hDown
    obtain ⟨T,hT⟩ := (tendsto_atTop_atBot.mp hDown) 0
    obtain ⟨C,hC⟩ := (hFin T).2
    refine ⟨max 0 C,?_⟩
    rintro _ ⟨t,rfl⟩
    rcases le_total t T with ht | ht
    · exact (hC ⟨t,⟨zero_le,ht⟩,rfl⟩).trans (le_max_right _ _)
    · exact (hT t ht).trans (le_max_left _ _)

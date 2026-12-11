-- Prove2me | solution 1 for StableMatchingBounds.geometricMeasure_Ici
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:37:35.177476+00:00
-- url     : https://prove2.me/submissions/d614c170-bb2d-4c7f-99be-59f1f8ea96b6

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Notation
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open StableMatchingBounds

theorem solution {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ (Set.Ici k) =
      ENNReal.ofReal ((1 - x) ^ k) := by
  have hp : (⟨x, hx.1.le, hx.2.le⟩ : unitInterval) ≠ 0 := by
    intro h; have := congrArg Subtype.val h; simp at this; linarith [hx.1]
  induction k with
  | zero => simp
  | succ n ih =>
    have hs : Set.Ici n = {n} ∪ Set.Ici (n+1) := by
      ext m; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff]; omega
    have hd : Disjoint {n} (Set.Ici (n+1)) := by
      rw [Set.disjoint_left]; intro m hm; simp at hm; simp [hm]
    have h1 := measure_union hd (measurableSet_Ici) (μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩)
    rw [← hs, ih, geometricMeasure_singleton hp] at h1
    have h0 : (0:ℝ) < 1 - x := by linarith [hx.2]
    have hr : (0:ℝ) ≤ (1 - x) ^ n * x := by have := hx.1; positivity
    have hr2 : (1 - x) ^ n * x ≤ (1 - x) ^ n := by
      have := hx.2; have : (0:ℝ) ≤ (1 - x) ^ n := by positivity
      nlinarith [hx.2, hx.1]
    have key : ENNReal.ofReal ((1 - x) ^ n) = ENNReal.ofReal ((1 - x) ^ n * x) + ENNReal.ofReal ((1 - x) ^ (n+1)) := by
      rw [← ENNReal.ofReal_add hr (by positivity)]; congr 1; ring
    have h2 : ENNReal.ofReal ((1 - x) ^ n * x) + (geometricMeasure ⟨x, hx.1.le, hx.2.le⟩) (Set.Ici (n + 1))
        = ENNReal.ofReal ((1 - x) ^ n * x) + ENNReal.ofReal ((1 - x) ^ (n+1)) := by
      rw [← key]; exact h1.symm
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp h2

-- Prove2me | solution 1 for Kyprianou.Ch07.accessibilitySetClosedV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:33:55.511906+00:00
-- url     : https://prove2.me/submissions/a66adbdc-c771-4105-a687-20f951028f23

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
theorem solution
    {Ω T : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : T → Ω → ℝ) :
    IsClosed {x : ℝ | ∀ ε : ℝ, 0 < ε → ∃ t : T, 0 < P {w | |X t w - x| < ε}} := by
  apply isOpen_compl_iff.mp
  apply Metric.isOpen_iff.mpr
  intro x hx
  change ¬ (∀ ε : ℝ, 0 < ε → ∃ t : T, 0 < P {w | |X t w - x| < ε}) at hx
  push Not at hx
  obtain ⟨ε, hε, hzero⟩ := hx
  refine ⟨ε / 2, by linarith, ?_⟩
  intro y hy
  have hy' : |y - x| < ε / 2 := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hy
  change ¬ (∀ δ : ℝ, 0 < δ → ∃ t : T, 0 < P {w | |X t w - y| < δ})
  intro h
  obtain ⟨t, ht⟩ := h (ε / 2) (by linarith)
  have hmono : {w : Ω | |X t w - y| < ε / 2} ⊆ {w | |X t w - x| < ε} := by
    intro w hw
    have hlt : |X t w - y| < ε / 2 := hw
    calc
      |X t w - x| = |(X t w - y) + (y - x)| := by ring_nf
      _ ≤ |X t w - y| + |y - x| := abs_add_le _ _
      _ < ε := by linarith
  exact (not_lt_of_ge (hzero t)) (ht.trans_le (measure_mono hmono))


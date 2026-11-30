-- Prove2me | solution 1 for Kyprianou.Ch05.measurableClosedCountableRangeGraphV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:52:22.858053+00:00
-- url     : https://prove2.me/submissions/fa0028bd-bc65-4b8f-8c08-decedcc223b7

import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Theorems.hex_ea.hex_ce.Thm_Kyprianou_Ch05_measurableCountableRangeGraphV1
open MeasureTheory Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false
/-- The graph of a closed countable range is measurable. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℝ) (hf : ∀ k, Measurable (f k)) :
    MeasurableSet {p : Ω × ℝ | p.2 ∈ closure (range (fun k => f k p.1))} := by
  convert Kyprianou.Ch05.measurableCountableRangeGraphV1 f hf using 1
  ext p
  simp only [mem_setOf_eq, Metric.mem_closure_iff]
  constructor
  · intro h n
    obtain ⟨b, ⟨k, rfl⟩, hk⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨k, by simpa [Real.dist_eq] using hk⟩
  · intro h ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hk⟩ := h n
    exact ⟨f k p.1, ⟨k, rfl⟩, by
      rw [Real.dist_eq]
      exact hk.trans hn⟩


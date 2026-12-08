-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.finite_measure_null_frontier_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:18:45.385346+00:00
-- url     : https://prove2.me/submissions/3c0e7840-9322-4562-b23a-11d189b61bd9

import Mathlib.MeasureTheory.Measure.Portmanteau

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [Nonempty Ω] [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    (μs : ℕ → FiniteMeasure Ω) (μ : FiniteMeasure Ω)
    (hμ : μ ≠ 0) (hT : Tendsto μs atTop (𝓝 μ))
    (E : Set Ω) (hE : (μ : Measure Ω) (frontier E) = 0) :
    Tendsto (fun n => (μs n : Measure Ω).real E) atTop (𝓝 ((μ : Measure Ω).real E)) := by
  have hn := FiniteMeasure.tendsto_normalize_of_tendsto hT hμ
  have hE' : μ.normalize (frontier E) = 0 := by
    rw [FiniteMeasure.normalize_eq_of_nonzero μ hμ]
    have h : μ (frontier E) = 0 := by
      change ((μ : Measure Ω) (frontier E)).toNNReal = 0
      simp only [hE, ENNReal.toNNReal_zero]
    rw [h,mul_zero]
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hn hE'
  have hprod := hT.mass.mul h
  have HH : Tendsto (fun n => μs n E) atTop (𝓝 (μ E)) := by
    simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using hprod
  exact NNReal.continuous_coe.continuousAt.tendsto.comp HH

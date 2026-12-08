-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.survivalProbabilityAtOrigin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:47:35.063508+00:00
-- url     : https://prove2.me/submissions/351e6b6a-76d6-4cc4-b556-7e3602eb201e

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → ℝ≥0∞) (hτ : Measurable τ) (hpos : ∀ᵐ w ∂P, 0 < τ w) :
    Tendsto (fun t : ℝ => P.real {w | ENNReal.ofReal t < τ w}) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  let S (t : ℝ) : Set Ω := {w | ENNReal.ofReal t < τ w}
  let F (t : ℝ) := (S t).indicator (fun _ : Ω => (1:ℝ))
  have hS (t : ℝ) : MeasurableSet (S t) := measurableSet_lt measurable_const hτ
  have hDCT : Tendsto (fun t => ∫ w, F t w ∂P) (𝓝[>] (0:ℝ)) (𝓝 (∫ _ : Ω, (1:ℝ) ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : Ω => (1:ℝ))
    · exact Eventually.of_forall (fun t => (measurable_const.indicator (hS t)).aestronglyMeasurable)
    · refine Eventually.of_forall (fun t => ae_of_all _ (fun w => ?_))
      by_cases hw : w ∈ S t <;> simp [F,Set.indicator,hw]
    · exact integrable_const _
    · filter_upwards [hpos] with w hw
      have hR : Tendsto ENNReal.ofReal (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞)) := by
        simpa only [ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
      apply tendsto_const_nhds.congr'
      filter_upwards [hR.eventually (Iio_mem_nhds hw)] with t ht
      have hSt : w ∈ S t := ht
      change (1:ℝ) = (S t).indicator (fun _ : Ω => (1:ℝ)) w
      exact (Set.indicator_of_mem hSt (fun _ : Ω => (1:ℝ))).symm
  have hM (t : ℝ) : (∫ w, F t w ∂P) = P.real (S t) := by
    change (∫ w, (S t).indicator (fun _ : Ω => (1:ℝ)) w ∂P) = _
    rw [integral_indicator_const 1 (hS t)]
    simp [smul_eq_mul]
  simpa [hM,S] using hDCT

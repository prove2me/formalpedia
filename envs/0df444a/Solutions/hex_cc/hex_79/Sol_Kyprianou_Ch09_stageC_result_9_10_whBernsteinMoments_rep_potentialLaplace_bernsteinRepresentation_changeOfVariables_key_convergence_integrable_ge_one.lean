-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_integrable_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T22:20:43.789877+00:00
-- url     : https://prove2.me/submissions/a3a9479d-c09f-468c-b09f-f25be957328a

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

theorem solution :
    ∀ (γ : Measure ℝ), IsFiniteMeasure γ →
      ∀ x : ℝ, 1 ≤ x → IntegrableOn (fun u : ℝ => u ^ (x - 1)) (Set.Ioc 0 1) γ := by
  intro γ hγ x hx
  haveI := hγ
  haveI : IsFiniteMeasure (γ.restrict (Set.Ioc 0 1)) :=
    isFiniteMeasure_of_le γ Measure.restrict_le_self
  have hcont : ContinuousOn (fun u : ℝ => u ^ (x - 1)) (Set.Ioi 0) :=
    fun u hu => (Real.continuousAt_rpow_const u (x - 1)
      (Or.inl (Set.mem_Ioi.1 hu).ne')).continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun u : ℝ => u ^ (x - 1)) (γ.restrict (Set.Ioc 0 1)) :=
    (hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ u ∂(γ.restrict (Set.Ioc 0 1)), ‖u ^ (x - 1)‖ ≤ 1 := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
    obtain ⟨hu0, hu1⟩ := Set.mem_Ioc.1 hu
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hu0) _)]
    exact Real.rpow_le_one (le_of_lt hu0) hu1 (sub_nonneg.2 hx)
  exact MeasureTheory.Integrable.mono' (integrable_const (1 : ℝ)) hmeas hbound

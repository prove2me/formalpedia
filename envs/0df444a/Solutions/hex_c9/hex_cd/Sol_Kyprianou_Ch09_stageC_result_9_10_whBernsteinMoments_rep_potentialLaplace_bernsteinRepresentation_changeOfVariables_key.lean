-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T07:55:32.665672+00:00
-- url     : https://prove2.me/submissions/3c912dc3-eff0-495e-a019-47ee1dfac837

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
import Theorems.hex_5a.hex_a7.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

theorem solution :
  ∀ (f : ℝ → ℝ) (γ : Measure ℝ),
    StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    γ (Set.Icc 0 1)ᶜ = 0 →
    IsFiniteMeasure γ →
    (∀ k : ℕ, f (k + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ) →
    ∀ x : ℝ, 0 < x → IntegrableOn (fun u : ℝ => u ^ (x - 1)) (Set.Ioc 0 1) γ ∧
      f x = ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂γ := by
  intro f γ hf hsupp hfin hmom x hx
  obtain ⟨hint, -, hval⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence
      f γ hf hsupp hfin hmom x hx
  exact ⟨hint, hval⟩

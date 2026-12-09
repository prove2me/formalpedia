-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.expectedSlidingLimitFromPathDCT
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:47:23.642317+00:00
-- url     : https://prove2.me/submissions/59b4d299-e581-4584-99b9-ae62acb007c8

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (V : Measure ℝ) [SFinite V]
    (F : ℕ → ℝ × Ω → ℝ) (hmF : ∀ n, Measurable (F n))
    (hIF : ∀ n, Integrable (F n) (V.prod P))
    (L M : Ω → ℝ) (hM : Integrable M P)
    (hBound : ∀ n, ∀ᵐ ω ∂P, ‖∫ s, F n (s,ω) ∂V‖ ≤ M ω)
    (hLimit : ∀ᵐ ω ∂P,
      Tendsto (fun n => ∫ s, F n (s,ω) ∂V) atTop (𝓝 (L ω))) :
    Tendsto (fun n => ∫ s, ∫ ω, F n (s,ω) ∂P ∂V) atTop (𝓝 (∫ ω,L ω ∂P)) := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun ω => ∫ s, F n (s,ω) ∂V) P :=
    (hIF n).swap.integral_prod_left.aestronglyMeasurable
  have H := tendsto_integral_of_dominated_convergence M hm hM hBound hLimit
  have he (n : ℕ) : (∫ ω, ∫ s,F n (s,ω) ∂V ∂P) = ∫ s, ∫ ω,F n (s,ω) ∂P ∂V :=
    (integral_prod_symm (F n) (hIF n)).symm.trans (integral_prod (F n) (hIF n))
  simp_rw [he] at H
  exact H

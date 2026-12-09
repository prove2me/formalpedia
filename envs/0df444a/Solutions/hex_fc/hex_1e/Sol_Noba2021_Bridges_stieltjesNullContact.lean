-- Prove2me | solution 1 for Noba2021.Bridges.stieltjesNullContact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:17:15.364709+00:00
-- url     : https://prove2.me/submissions/e2533bac-1c3b-4f73-a28a-e0de82038e76

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (A : StieltjesFunction ℝ) (E : Set ℝ)
    (hE : A.measure E = 0) :
    (∀ s t : ℝ, s ≤ t → Ioc s t ⊆ E → A t = A s) ∧
    (∀ s t : ℝ, s < t → Ioo s t ⊆ E → leftLim A t = A s) ∧
    (∀ t ∈ E, leftLim A t = A t) := by
  refine ⟨?_,?_,?_⟩
  · intro s t hst hsub
    have hh := measure_mono_null (μ := A.measure) hsub hE
    rw [A.measure_Ioc] at hh
    exact le_antisymm (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hh)) (A.mono hst)
  · intro s t hst hsub
    have hh := measure_mono_null (μ := A.measure) hsub hE
    rw [A.measure_Ioo] at hh
    exact le_antisymm (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hh)) (A.mono.le_leftLim hst)
  · intro t ht
    have hh := measure_mono_null (μ := A.measure) (singleton_subset_iff.mpr ht) hE
    rw [A.measure_singleton] at hh
    exact le_antisymm (A.mono.leftLim_le le_rfl) (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hh))

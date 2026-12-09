-- Prove2me | solution 1 for Noba2021.Bridges.addInitialAtomSingular
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:51:13.050897+00:00
-- url     : https://prove2.me/submissions/3de5b8dc-0fee-4dce-ba9e-1746747fa828

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ ν : Measure ℝ) (c : ℝ≥0∞) (h : μ ⟂ₘ ν) (hn : ν {0} = 0) :
    (μ + c • Measure.dirac (0:ℝ)) ⟂ₘ ν := by
  obtain ⟨S,hSm,hmu,hnu⟩ := h
  let T := S \ ({0} : Set ℝ)
  have hTm : MeasurableSet T := hSm.diff (measurableSet_singleton 0)
  refine ⟨T,hTm,?_,?_⟩
  · rw [Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ hTm]
    have hn0 : (0:ℝ) ∉ T := by simp [T]
    have hzero : μ T = 0 := measure_mono_null diff_subset hmu
    simp [hn0,hzero]
  · have hh : Tᶜ ⊆ Sᶜ ∪ ({0} : Set ℝ) := by
      intro t ht
      by_cases h : t ∈ S
      · exact Or.inr (by by_contra ht0; exact ht ⟨h,ht0⟩)
      · exact Or.inl h
    exact measure_mono_null hh (measure_union_null hnu hn)

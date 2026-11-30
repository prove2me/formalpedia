-- Prove2me | solution 1 for QStateSearch.QS4.uniformSphere_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:59:54.284281+00:00
-- url     : https://prove2.me/submissions/2570fe79-b80c-42b2-8e54-8b17a8bd2799

import Mathlib
import Definitions.hex_96.hex_91.Def_OptimalSpectrum_Entangled_uniformSphere

open MeasureTheory OptimalSpectrum.Entangled Metric Set

namespace QStateSearch.QS4.HaarFacts

theorem uniformSphere_facts_aux (D : ℕ) :
    (∀ᵐ ψ ∂(uniformSphere D), ‖ψ‖ = 1) ∧ IsFiniteMeasure (uniformSphere D) ∧
      (1 ≤ D → IsProbabilityMeasure (uniformSphere D)) := by
  set μ : Measure (EuclideanSpace ℂ (Fin D)) := volume
  have hval : Measurable (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin D)) 1 → _) :=
    measurable_subtype_coe
  have huniv : uniformSphere D univ = (μ.toSphere univ)⁻¹ * μ.toSphere univ := by
    simp only [uniformSphere]
    rw [Measure.map_apply hval MeasurableSet.univ]
    simp [μ]
  have hfin : μ.toSphere univ ≠ ⊤ := measure_ne_top _ _
  refine ⟨?_, ?_, ?_⟩
  · simp only [uniformSphere]
    rw [ae_map_iff hval.aemeasurable]
    · exact Filter.Eventually.of_forall fun x => by simp
    · exact measurableSet_eq_fun measurable_norm measurable_const
  · constructor
    rw [huniv]
    by_cases h0 : μ.toSphere univ = 0
    · simp [h0]
    · rw [ENNReal.inv_mul_cancel h0 hfin]; exact ENNReal.one_lt_top
  · intro hD
    constructor
    have : Nontrivial (EuclideanSpace ℂ (Fin D)) := by
      have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
      infer_instance
    have h0 : μ.toSphere univ ≠ 0 := by
      intro h
      exact Measure.toSphere_ne_zero μ (Measure.measure_univ_eq_zero.mp h)
    rw [huniv, ENNReal.inv_mul_cancel h0 hfin]


end QStateSearch.QS4.HaarFacts

open MeasureTheory OptimalSpectrum.Entangled in
theorem solution (D : ℕ) :
    (∀ᵐ ψ ∂(uniformSphere D), ‖ψ‖ = 1) ∧ IsFiniteMeasure (uniformSphere D) ∧
      (1 ≤ D → IsProbabilityMeasure (uniformSphere D)) :=
  QStateSearch.QS4.HaarFacts.uniformSphere_facts_aux D

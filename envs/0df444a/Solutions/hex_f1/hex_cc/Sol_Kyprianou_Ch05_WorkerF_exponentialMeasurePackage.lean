-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.exponentialMeasurePackage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:00:39.900056+00:00
-- url     : https://prove2.me/submissions/e4f27de8-94d7-4169-a18d-26d3544ccadf

import Theorems.hex_25.hex_91.Thm_Kyprianou_Ch05_WorkerF_exponentialDensityKernelFormulas
import Theorems.hex_0a.hex_9f.Thm_Kyprianou_Ch05_WorkerF_exponentialKernelNoAtoms
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Construct the exponential probability measure and evaluate its positive tails and Laplace transforms. -/
theorem solution
    (a : ℝ) (ha : 0 < a) :
    ∃ E : Measure ℝ, IsProbabilityMeasure E ∧ E (Iio 0) = 0 ∧
      (∀ u : ℝ, E {u} = 0) ∧
      (∀ u : ℝ, 0 ≤ u → E (Ioi u) = ENNReal.ofReal (Real.exp (-a*u))) ∧
      (∀ b : ℝ, 0 ≤ b →
        (∫⁻ v, ENNReal.ofReal (Real.exp (-b*v)) ∂E) = ENNReal.ofReal (a/(a+b))) := by
  let g : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (a*Real.exp (-a*v))
  let E := ((volume : Measure ℝ).restrict (Ioi 0)).withDensity g
  have hg : Measurable g := by fun_prop
  obtain ⟨ht,hL⟩ := Kyprianou.Ch05.WorkerF.exponentialDensityKernelFormulas a ha
  have hprob : IsProbabilityMeasure E := by
    constructor
    change (((volume : Measure ℝ).restrict (Ioi 0)).withDensity g) univ = 1
    rw [withDensity_apply g MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (a*Real.exp (-a*v))) = 1
    rw [ht]
    simp
  have hs : E (Iio 0) = 0 := by
    apply withDensity_absolutelyContinuous
    rw [Measure.restrict_apply measurableSet_Iio]
    have hdis : Iio (0 : ℝ) ∩ Ioi 0 = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false]
      exact fun h => (not_lt_of_ge h.1.le) h.2
    rw [hdis, measure_empty]
  refine ⟨E,hprob,hs,Kyprianou.Ch05.WorkerF.exponentialKernelNoAtoms g,?_,?_⟩
  · intro u hu
    change (((volume : Measure ℝ).restrict (Ioi 0)).withDensity g) (Ioi u) = _
    rw [withDensity_apply g measurableSet_Ioi,
      Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hu)]
    exact ht u
  · intro b hb
    change (∫⁻ v, ENNReal.ofReal (Real.exp (-b*v)) ∂
      (((volume : Measure ℝ).restrict (Ioi 0)).withDensity g)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hg (by fun_prop)]
    exact hL b hb

-- Prove2me | solution 1 for Kyprianou.Ch05.finiteKernelMarkedPushforwardMeasurableGenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:26:37.335184+00:00
-- url     : https://prove2.me/submissions/c541dad8-8d24-4bab-ac7a-3fdda3e4ce36

import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Generic mark-space extension: finiteKernelMarkedPushforwardMeasurable. -/
theorem solution
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (κ : ProbabilityTheory.Kernel Omega (Real × E))
    (hκ : ∀ w, IsFiniteMeasure (κ w)) :
    Measurable (fun w => Measure.map
      (fun z : Real × E => ((z.1.toNNReal, w), z.2)) (κ w)) := by
  let J : Omega × (Real × E) → ((NNReal × Omega) × E) :=
    fun z => ((z.2.1.toNNReal, z.1), z.2.2)
  have hJ : Measurable J :=
    ((continuous_real_toNNReal.measurable.comp measurable_snd.fst).prodMk
      measurable_fst).prodMk measurable_snd.snd
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have he : (fun w => (Measure.map (fun z : Real × E =>
      ((z.1.toNNReal, w), z.2)) (κ w)) S) =
      fun w => κ w (Prod.mk w ⁻¹' (J ⁻¹' S)) := by
    funext w
    exact Measure.map_apply (hJ.comp measurable_prodMk_left) hS
  rw [he]
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite (hJ hS) hκ

-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_lsc_intrinsic_jump_measure_real_time_kernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:15:37.406291+00:00
-- url     : https://prove2.me/submissions/1baeb0cd-14a8-4f77-9e05-787c4f6e68b8

import Theorems.hex_eb.hex_35.Thm_AvramDividend_Classical_avram_wave5_02a_actual_source_intrinsic_sfinite_kernel
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Kernel.Composition.MapComap
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section

open AvramDividend.Classical
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) :
    ∃ κ : Kernel Ω (ℝ × ℝ), IsSFiniteKernel κ ∧
      (∀ ω, κ ω =
        (((Measure.count.restrict {u : ℝ≥0 |
          0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
          (fun u : ℝ≥0 => (u, X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u))).map
          (fun p : ℝ≥0 × ℝ => ((p.1 : ℝ), p.2)))) ∧
      (∀ (s t : ℝ≥0) (B : Set ℝ), MeasurableSet B → ∀ ω,
        κ ω (Ioc (s : ℝ) (t : ℝ) ×ˢ B) =
          ((Measure.count.restrict {u : ℝ≥0 |
            0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
            (fun u : ℝ≥0 => (u, X.X u ω -
              Function.leftLim (fun v : ℝ≥0 => X.X v ω) u))) (Ioc s t ×ˢ B)) := by
  obtain ⟨K,hK,hEq⟩ := avram_wave5_02a_actual_source_intrinsic_sfinite_kernel X
  let : IsSFiniteKernel K := hK
  let f : ℝ≥0 × ℝ → ℝ × ℝ := fun p => ((p.1 : ℝ), p.2)
  have hf : Measurable f := (measurable_coe_nnreal_real.comp measurable_fst).prodMk measurable_snd
  refine ⟨K.map f, inferInstance, ?_, ?_⟩
  · intro ω
    rw [Kernel.map_apply _ hf,hEq]
  · intro s t B hB ω
    rw [Kernel.map_apply' _ hf _ (measurableSet_Ioc.prod hB),hEq]
    congr 1

-- Prove2me | solution 1 for Noba2021.Bridges.convolutionLipschitzFirstMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:23:49.963347+00:00
-- url     : https://prove2.me/submissions/3371c031-744f-43b2-b9e0-98d36c321613

import Theorems.hex_ca.hex_f4.Thm_Noba2021_Bridges_lipschitzShiftIntegrable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun z : ℝ => z) μ) (hν : Integrable (fun z : ℝ => z) ν)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) :
    IsProbabilityMeasure (μ∗ν) ∧ Integrable (fun z : ℝ => z) (μ∗ν) ∧
      ∀ x, Integrable (fun p : ℝ × ℝ => w (x+p.1+p.2)) (μ.prod ν) ∧
        (∫ z, w (x+z) ∂(μ∗ν))=∫ p : ℝ × ℝ, w (x+p.1+p.2) ∂(μ.prod ν) := by
  let f (z : ℝ × ℝ) := z.1+z.2
  have hf : Measurable f := measurable_fst.add measurable_snd
  have hI : Integrable f (μ.prod ν) := (hμ.comp_fst ν).add (hν.comp_snd μ)
  have hp : IsProbabilityMeasure (μ∗ν) := by
    change IsProbabilityMeasure (Measure.map f (μ.prod ν))
    exact Measure.isProbabilityMeasure_map hf.aemeasurable
  have hA : Integrable (fun z : ℝ => z) (μ∗ν) := by
    change Integrable (fun z : ℝ => z) (Measure.map f (μ.prod ν))
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hf.aemeasurable).mpr hI
  refine ⟨hp,hA,fun x => ?_⟩
  letI : IsProbabilityMeasure (μ∗ν) := hp
  have hh := Noba2021.Bridges.lipschitzShiftIntegrable (μ∗ν) hA w L hw x
  have hwm : AEStronglyMeasurable (fun z => w (x+z)) (Measure.map f (μ.prod ν)) :=
    (hw.continuous.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  have he : (fun p : ℝ × ℝ => w (x+p.1+p.2))=(fun z => w (x+z))∘f := by
    funext p
    change w (x+p.1+p.2)=w (x+(p.1+p.2))
    rw [add_assoc]
  rw [he]
  refine ⟨(integrable_map_measure hwm hf.aemeasurable).mp hh,?_⟩
  exact integral_map hf.aemeasurable hwm

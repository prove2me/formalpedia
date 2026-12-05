-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positive_moment_laplace_completion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:53:19.000885+00:00
-- url     : https://prove2.me/submissions/aef66df9-8b27-453f-a06c-7c8f5ec2a78b

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08
open scoped NNReal ENNReal

private theorem realIntegralAscendsToCompletion {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (g : Ω → ℝ) (hg : Integrable g P) :
    Integrable g P.completion ∧ (∫ w, g w ∂P.completion) = ∫ w, g w ∂P := by
  let j : NullMeasurableSpace Ω P → Ω := fun w => w
  have hj : Measurable j := fun _ hs => hs.nullMeasurableSet
  have hmap : Measure.map j P.completion = P := by
    ext s hs
    rw [Measure.map_apply hj hs]
    rfl
  have hm : AEStronglyMeasurable g (Measure.map j P.completion) := hmap.symm ▸ hg.aestronglyMeasurable
  have hI : Integrable g (Measure.map j P.completion) := hmap.symm ▸ hg
  have hi := (integrable_map_measure hm hj.aemeasurable).mp hI
  have he := integral_map hj.aemeasurable hm
  rw [hmap] at he
  exact ⟨hi, he.symm⟩

/-- The ordinary nonnegative Laplace exponent is unchanged by completion. -/
theorem solution (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) :
    letI : IsProbabilityMeasure P.completion := ⟨by change P (Set.univ : Set Ω) = 1; exact measure_univ⟩
    ∀ Dc : SpectrallyNegativeModel (NullMeasurableSpace Ω P) P.completion,
      Dc.X = D.X →
      IsLaplaceExponent (SpectrallyNegativeModel.toData P.completion Dc) ψ := by
  intro Dc hX β t hβ ht
  letI : IsProbabilityMeasure P.completion := ⟨by change P (Set.univ : Set Ω) = 1; exact measure_univ⟩
  obtain ⟨hI,hEq⟩ := hψ β t hβ ht
  obtain ⟨hJ,hV⟩ := realIntegralAscendsToCompletion P (fun w => Real.exp (β * D.X t w)) hI
  change Integrable (fun w => Real.exp (β * Dc.X t w)) P.completion ∧
    ψ β = Real.log (∫ w, Real.exp (β * Dc.X t w) ∂P.completion) / (t : ℝ)
  rw [hX,hV]
  exact ⟨hJ,hEq⟩

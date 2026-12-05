-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_full_moment_exponent_completion_transfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:41:58.644142+00:00
-- url     : https://prove2.me/submissions/ce23af13-5397-4345-8feb-e598e83265b3

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_bd.hex_0c.Thm_Kyprianou_Ch08_StageB_realIntegralDescendsFromCompletionV1
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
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

theorem solution (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsFullMomentLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (θ : ℝ) (hθ : Integrable (fun w => Real.exp (θ * D.X 1 w)) P) :
    letI : IsProbabilityMeasure P.completion := ⟨by change P (Set.univ : Set Ω) = 1; exact measure_univ⟩
    ∀ Dc : SpectrallyNegativeModel (NullMeasurableSpace Ω P) P.completion,
      Dc.X = D.X →
      IsFullMomentLaplaceExponent (SpectrallyNegativeModel.toData P.completion Dc) ψ ∧
        Integrable (fun w => Real.exp (θ * Dc.X 1 w)) P.completion := by
  intro Dc hX
  letI : IsProbabilityMeasure P.completion := ⟨by
    change P (Set.univ : Set Ω) = 1
    exact measure_univ⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro β t hβ ht
    obtain ⟨hI,hEq⟩ := hψ.1 β t hβ ht
    obtain ⟨hJ,hV⟩ := realIntegralAscendsToCompletion P (fun w => Real.exp (β * D.X t w)) hI
    change Integrable (fun w => Real.exp (β * Dc.X t w)) P.completion ∧
      ψ β = Real.log (∫ w, Real.exp (β * Dc.X t w) ∂P.completion) / (t : ℝ)
    rw [hX,hV]
    exact ⟨hJ,hEq⟩
  · intro β t ht hI
    change Integrable (fun w => Real.exp (β * Dc.X t w)) P.completion at hI
    rw [hX] at hI
    obtain ⟨hJ,hEq⟩ := realIntegralDescendsFromCompletionV1 P (fun w => Real.exp (β * D.X t w)) hI
    obtain ⟨hpos,hval⟩ := hψ.2 β t ht hJ
    change 0 < (∫ w, Real.exp (β * Dc.X t w) ∂P.completion) ∧
      ψ β = Real.log (∫ w, Real.exp (β * Dc.X t w) ∂P.completion) / (t : ℝ)
    rw [hX,hEq]
    exact ⟨hpos,hval⟩
  · rw [hX]
    exact (realIntegralAscendsToCompletion P (fun w => Real.exp (θ*D.X 1 w)) hθ).1

-- Prove2me | solution 1 for FoundationsML.ModelSelection.leave_one_out_error_unbiased
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:06:16.749681+00:00
-- url     : https://prove2.me/submissions/caaf5347-b285-4ec4-9d66-692b52d061b2

import Mathlib

open MeasureTheory

theorem solution {Z : Type*} [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]
    (k : ℕ) (g : (Fin k → Z) → Z → ℝ) (hg : Measurable (Function.uncurry g))
    (hb : ∀ S z, g S z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ S, (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), g (Fin.removeNth i S) (S i)
        ∂(Measure.pi fun _ : Fin (k + 1) => D) =
      ∫ S', (∫ z, g S' z ∂D) ∂(Measure.pi fun _ : Fin k => D) := by
  set μ := Measure.pi fun _ : Fin (k + 1) => D
  set ν := Measure.pi fun _ : Fin k => D
  set F : Z × (Fin k → Z) → ℝ := fun p => g p.2 p.1 with hF
  have hFm : Measurable F := hg.comp (measurable_snd.prodMk measurable_fst)
  have hFi : Integrable F (D.prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb _ _).1]
    exact (hb _ _).2
  have hterm : ∀ i : Fin (k + 1), ∫ S, g (Fin.removeNth i S) (S i) ∂μ = ∫ S', (∫ z, g S' z ∂D) ∂ν := by
    intro i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => D) i
    have h1 := hmp.integral_comp' F
    have h2 : ∀ S : Fin (k + 1) → Z,
        F (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Z) i S) =
          g (Fin.removeNth i S) (S i) := by
      intro S
      rfl
    simp only [h2] at h1
    rw [h1, integral_prod_symm F hFi]
  have hint : ∀ i : Fin (k + 1), Integrable (fun S : Fin (k + 1) → Z => g (Fin.removeNth i S) (S i)) μ := by
    intro i
    have hm : Measurable (fun S : Fin (k + 1) → Z => g (Fin.removeNth i S) (S i)) := by
      have : (fun S : Fin (k + 1) → Z => g (Fin.removeNth i S) (S i)) =
          F ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Z) i) := by
        funext S; rfl
      rw [this]
      exact hFm.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Z) i).measurable
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun S => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb _ _).1]
    exact (hb _ _).2
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hint i)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

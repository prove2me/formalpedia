-- Prove2me | solution 1 for FoundationsML.ModelSelection.nfold_cv_error_unbiased
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:08:52.879133+00:00
-- url     : https://prove2.me/submissions/8b6f9fe0-a94d-4f37-b52c-b1e6638ee3bd

import Mathlib
import Theorems.hex_ee.hex_7b.Thm_FoundationsML_ModelSelection_leave_one_out_error_unbiased

open MeasureTheory FoundationsML.ModelSelection

theorem solution {Z : Type*} [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]
    (k r : ℕ) (hr : 0 < r) (g : (Fin k → Fin r → Z) → Z → ℝ) (hg : Measurable (Function.uncurry g))
    (hb : ∀ S z, g S z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ S, (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1),
        ((1 / (r : ℝ)) * ∑ j : Fin r, g (Fin.removeNth i S) (S i j))
        ∂(Measure.pi fun _ : Fin (k + 1) => Measure.pi fun _ : Fin r => D) =
      ∫ S', (∫ z, g S' z ∂D) ∂(Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin r => D) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set G : (Fin k → Fin r → Z) → (Fin r → Z) → ℝ :=
    fun S' T => (1 / (r : ℝ)) * ∑ j : Fin r, g S' (T j) with hG
  have hGm : Measurable (Function.uncurry G) := by
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ (fun j _ => ?_)
    exact hg.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hGb : ∀ S' T, G S' T ∈ Set.Icc (0 : ℝ) 1 := by
    intro S' T
    have h0 : 0 ≤ ∑ j : Fin r, g S' (T j) := Finset.sum_nonneg (fun j _ => (hb _ _).1)
    have h1 : ∑ j : Fin r, g S' (T j) ≤ r := by
      calc ∑ j : Fin r, g S' (T j) ≤ ∑ _j : Fin r, (1 : ℝ) :=
            Finset.sum_le_sum (fun j _ => (hb _ _).2)
        _ = r := by simp
    simp only [hG, Set.mem_Icc]
    constructor
    · positivity
    · rw [div_mul_eq_mul_div, one_mul, div_le_one hr']; exact h1
  have L := leave_one_out_error_unbiased (Measure.pi fun _ : Fin r => D) k G hGm hGb
  simp only [hG] at L
  rw [L]
  congr 1
  funext S'
  have hint : ∀ j : Fin r, Integrable (fun T : Fin r → Z => g S' (T j))
      (Measure.pi fun _ : Fin r => D) := by
    intro j
    have hm : Measurable (fun T : Fin r → Z => g S' (T j)) :=
      hg.comp (measurable_const.prodMk (measurable_pi_apply j))
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun T => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb _ _).1]
    exact (hb _ _).2
  have hgz : Measurable (fun z => g S' z) := hg.comp (measurable_const.prodMk measurable_id)
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hint j)]
  have he : ∀ j : Fin r, ∫ T, g S' (T j) ∂(Measure.pi fun _ : Fin r => D) = ∫ z, g S' z ∂D :=
    fun j => integral_comp_eval (μ := fun _ : Fin r => D) hgz.aestronglyMeasurable
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

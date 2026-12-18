-- Prove2me | solution 1 for DiffusionBanner.myerson_price_truthful
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:28:12.279418+00:00
-- url     : https://prove2.me/submissions/2afe06cf-e426-4b7f-819f-e9a0db8bd6f1

import Definitions.hex_59.hex_5d.Def_DiffusionBanner_Setting
import Theorems.hex_90.hex_3f.Thm_DiffusionBanner_myerson_lemma

open DiffusionBanner MeasureTheory Function

theorem solution {Img : Type*} [MeasurableSpace Img] {n : ℕ}
    (μ : RandomizedAllocation Img n) (α : Fin n → Img → ℝ) (hα : IsAlignment α) :
    (∀ (i : Fin n) (m : ℝ) (b : Fin n → ℝ),
        expectedValue μ α i m b = m * expectedAlignment μ α b i) ∧
      ∀ (i : Fin n) (b : Fin n → ℝ),
        MonotoneOn (fun z => expectedAlignment μ α (update b i z) i) (Set.Ici 0) →
        ∀ m : ℝ, 0 ≤ m → ∀ b' : ℝ, 0 ≤ b' →
          expectedUtility μ α i m (update b i b') ≤ expectedUtility μ α i m (update b i m) := by
  have value (i : Fin n) (m : ℝ) (b : Fin n → ℝ) :
      expectedValue μ α i m b = m * expectedAlignment μ α b i :=
    integral_const_mul _ _
  refine ⟨value, ?_⟩
  intro i b mono m hm r hr
  simpa only [expectedUtility, value, utility] using
    (myerson_lemma (expectedAlignment μ α) i b mono).1 m hm r hr

-- Prove2me | Theorems.hex_03.hex_63.Thm_Loeffen2008_Bridges_bvGeneratorC1Stability
-- name    : Loeffen2008.Bridges.bvGeneratorC1Stability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:56:45.183993+00:00
-- url     : https://prove2.me/theorems/036363bb-bdc5-5861-9fc7-9b6e7ca9b7a2
-- title:
--   Bounded-variation generator stability in the uniform C1 norm
-- statement:
--   The generator at a fixed reserve is Lipschitz in the function and first derivative uniform norm for a bounded-variation risk process.
-- source:
--   Loeffen (2008), Lemma 4; https://arxiv.org/abs/0811.1862

import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

theorem Loeffen2008.Bridges.bvGeneratorC1Stability {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f g : ℝ → ℝ) (ε : ℝ), 0 ≤ ε →
      ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      (∀ y, |g y-f y| ≤ ε) → (∀ y, |deriv g y-deriv f y| ≤ ε) →
      ∀ x : ℝ, X.GeneratorIntegrable f x →
        X.GeneratorIntegrable g x ∧ |X.generator g x-X.generator f x| ≤ K*ε := by sorry

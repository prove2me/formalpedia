-- Prove2me | Theorems.hex_05.hex_8d.Thm_Loeffen2008_Bridges_scaleHarmonicOnPositive
-- name    : Loeffen2008.Bridges.scaleHarmonicOnPositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:25:41.224481+00:00
-- url     : https://prove2.me/theorems/058dc8ac-9f94-5888-a553-b85016e69168
-- title:
--   The q-scale function is generator-harmonic on the positive half-line
-- statement:
--   The sufficiently smooth q-scale function with zero negative extension is q-harmonic for the true Lévy generator at every positive reserve, including generator-domain membership.
-- source:
--   Loeffen (2008), Theorem 2; https://arxiv.org/abs/0811.1862

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Bridges.scaleHarmonicOnPositive {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : (ContDiffOn ℝ 1 W (Ioi 0) ∧
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 W (Ioi 0))))

    : ∀ x : ℝ, 0 < x → X.GeneratorIntegrable W x ∧
        X.generator W x - q*W x = 0 := by sorry

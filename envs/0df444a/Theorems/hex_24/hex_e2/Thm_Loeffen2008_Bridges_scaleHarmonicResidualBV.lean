-- Prove2me | Theorems.hex_24.hex_e2.Thm_Loeffen2008_Bridges_scaleHarmonicResidualBV
-- name    : Loeffen2008.Bridges.scaleHarmonicResidualBV
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:30:59.162938+00:00
-- url     : https://prove2.me/theorems/24e25da0-3d50-5edb-9e58-a639aad4ee9a
-- title:
--   Scale function generator identity with bounded variation
-- statement:
--   For the nonmonotone spectrally negative Lévy process of bounded variation, its sufficiently smooth q-scale function has generator equal to q times its value at each positive reserve.
-- source:
--   Loeffen (2008), Lemma 5; https://arxiv.org/abs/0811.1862

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Bridges.scaleHarmonicResidualBV {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hBV : X.BoundedVariation)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0)) :
    ∀ x : ℝ, 0 < x → X.generator W x - q*W x = 0 := by sorry

-- Prove2me | Theorems.hex_35.hex_61.Thm_Loeffen2008_Full_zero_barrier_boundary_value
-- name    : Loeffen2008.Full.zero_barrier_boundary_value
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:25:07.868129+00:00
-- url     : https://prove2.me/theorems/35614439-95c9-5b9e-971d-d7c7f1c3bc86
-- title:
--   Zero-barrier boundary valuation and nonnegativity
-- statement:
--   At initial capital and barrier zero, the discounted reflected dividend reward is the nonnegative scale-function ratio with the right-derivative convention at zero. This includes immediate ruin for unbounded variation or infinite jump activity and the bounded-variation finite-activity case.
-- source:
--   Loeffen (2008), Proposition 1, reprint pp. 4–5; https://arxiv.org/pdf/0811.1862

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.zero_barrier_boundary_value
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0)) :
    0 ≤ barrierValue W 0 0 ∧
      dividendValue X q 0 (barrierStrategy X 0 0) = ENNReal.ofReal (barrierValue W 0 0) := by sorry

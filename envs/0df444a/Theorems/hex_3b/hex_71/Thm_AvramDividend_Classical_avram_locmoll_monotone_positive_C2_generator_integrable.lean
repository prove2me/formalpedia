-- Prove2me | Theorems.hex_3b.hex_71.Thm_AvramDividend_Classical_avram_locmoll_monotone_positive_C2_generator_integrable
-- name    : AvramDividend.Classical.avram_locmoll_monotone_positive_C2_generator_integrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:43:57.115959+00:00
-- url     : https://prove2.me/theorems/3b71ae61-ed05-5fb6-98bb-103b16912a5d
-- title:
--   Generator integrability for a monotone nonnegative positive-interior C2 test
-- statement:
--   At a positive interior point the negative-jump generator of a nonnegative monotone test smooth on the positive half-line is integrable by local quadratic and bounded large-mark estimates.
-- source:
--   Specialisation of the proved uniform quadratic truncation envelope.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_monotone_positive_C2_generator_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (V : ℝ → ℝ) (hVmono : Monotone V) (hVnonneg : ∀ t, 0 ≤ V t)
    (hV : ContDiffOn ℝ 2 V (Ioi 0)) (y : ℝ) (hy : 0 < y) :
    X.GeneratorIntegrable V y := by sorry

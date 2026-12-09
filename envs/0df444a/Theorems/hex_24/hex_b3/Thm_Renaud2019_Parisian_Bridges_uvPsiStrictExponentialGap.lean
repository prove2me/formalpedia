-- Prove2me | Theorems.hex_24.hex_b3.Thm_Renaud2019_Parisian_Bridges_uvPsiStrictExponentialGap
-- name    : Renaud2019.Parisian.Bridges.uvPsiStrictExponentialGap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:40.488512+00:00
-- url     : https://prove2.me/theorems/24b34ad5-2438-5270-9ac8-e4e62bfbc10f
-- title:
--   An unbounded-variation spectrally negative Lévy exponent has strictly positive exponential gap
-- statement:
--   The compensation terms cancel before integration. Positive Gaussian variance or nonzero negative jump mass makes the remaining variance-plus-square expression strictly positive.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_78.hex_50.Thm_AvramDividend_Classical_exp_compensated_jump_integrable_levy
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- The gap between the second and twice the first Laplace exponent is
strictly positive for an unbounded-variation model. The compensators cancel
before integration, leaving the Gaussian variance and a nonnegative jump
square. -/

theorem Renaud2019.Parisian.Bridges.uvPsiStrictExponentialGap {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hBV : ¬ L.BoundedVariation) : 2*L.ψ 1 < L.ψ 2 := by sorry

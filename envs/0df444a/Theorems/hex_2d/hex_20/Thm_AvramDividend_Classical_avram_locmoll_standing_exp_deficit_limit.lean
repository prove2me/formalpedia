-- Prove2me | Theorems.hex_2d.hex_20.Thm_AvramDividend_Classical_avram_locmoll_standing_exp_deficit_limit
-- name    : AvramDividend.Classical.avram_locmoll_standing_exp_deficit_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:43:11.167071+00:00
-- url     : https://prove2.me/theorems/2d209ef3-88af-5695-9564-0f30fb5fbfe2
-- title:
--   Exponential deficit integrability and small-time slope for the original integrable Lévy process
-- statement:
--   Under Standing the exponential deficit exp(z)-1-z is integrable against the source and jump measure. Its normalised small-time expectation converges to half the Gaussian variance plus the jump deficit integral, by subtracting the proved first-moment slope from the exponential slope.
-- source:
--   Supporting lemma for 236ff61f-7bbe-42c7-a6d3-5936810eac48; extends 404387e9 and a0060cf1.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_standing_exp_deficit_limit
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) :
    (∀ t : ℝ≥0, Integrable (fun ω => Real.exp (X.X t ω)-1-X.X t ω) P) ∧
    IntegrableOn (fun z : ℝ => Real.exp z-1-z) (Iio 0) X.ν ∧
    X.ψ 1 = X.c + (∫ z in Iic (-1 : ℝ), z ∂X.ν) + X.σ^2/2 +
      (∫ z in Iio (0 : ℝ), Real.exp z-1-z ∂X.ν) ∧
    Tendsto (fun h : ℝ => (∫ ω, Real.exp (X.X h.toNNReal ω)-1-X.X h.toNNReal ω ∂P)/h)
      (𝓝[>] (0 : ℝ)) (𝓝 (X.σ^2/2 + ∫ z in Iio (0 : ℝ), Real.exp z-1-z ∂X.ν)) := by sorry

-- Prove2me | Theorems.hex_22.hex_2f.Thm_AvramDividend_Penalty2015_proposition6_1
-- name    : AvramDividend.Penalty2015.proposition6_1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:19:57.016511+00:00
-- url     : https://prove2.me/theorems/222f354a-b2c8-5567-92a5-dd6300df9d2c
-- title:
--   Proposition 6.1 (Single-band value)
-- statement:
--   The expected discounted net dividends and penalty of a single band with positive upper boundary equal the scale-function band profile (6.1). Below the upper boundary the value is the Gerber–Shiu transform plus a scale-function multiple; above it the value grows with unit slope.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Proposition 6.1.

import Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem proposition6_1 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (l b : ℝ) (hb : BandLevels K 0 l b) (hbpos : 0 < b) :
    ∀ x ≥ 0, actualBandValue L q K w l b x =
      bandProfile K W (gerberFunction L q W w) w l b x := by
  sorry

end AvramDividend.Penalty2015

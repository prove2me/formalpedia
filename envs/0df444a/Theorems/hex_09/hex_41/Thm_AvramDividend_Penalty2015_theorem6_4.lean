-- Prove2me | Theorems.hex_09.hex_41.Thm_AvramDividend_Penalty2015_theorem6_4
-- name    : AvramDividend.Penalty2015.theorem6_4
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:21:19.416297+00:00
-- url     : https://prove2.me/theorems/0941562e-2c19-5e6f-b560-d8eecd801100
-- title:
--   Theorem 6.4 (First optimal dividend band)
-- statement:
--   The largest-width, last-lower-level maximising band exists at finite levels; in the zero-cost case the last maximum is the reflecting barrier. Its value agrees with the optimal value for reserves up to its upper level, and has the scale-function representation.
--
--   The selected single band is admissible, including the positive-fee payment-size constraint.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Theorem 6.4.

import Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem theorem6_4 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w) :
    let F := gerberFunction L q W w
    ∃ l b : ℝ, IsLastBand K 0 W F l b ∧
      ∀ x ∈ Icc 0 b, IsPolicy L q K x (singleBandDividends L K x l b) ∧
        optimalValue L .through q K w x =
        actualBandValue L q K w l b x ∧
        actualBandValue L q K w l b x = bandProfile K W F w l b x := by
  sorry

end AvramDividend.Penalty2015

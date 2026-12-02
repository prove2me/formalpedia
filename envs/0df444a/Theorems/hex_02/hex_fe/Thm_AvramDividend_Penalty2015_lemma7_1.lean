-- Prove2me | Theorems.hex_02.hex_fe.Thm_AvramDividend_Penalty2015_lemma7_1
-- name    : AvramDividend.Penalty2015.lemma7_1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:21:58.265291+00:00
-- url     : https://prove2.me/theorems/02fe8702-eda2-52ef-ad22-6de8332bccea
-- title:
--   Lemma 7.1 (Reward when a second band is needed)
-- statement:
--   If the selected first band is suboptimal above its upper level, shifting its value profile by that level gives an affine mixed stopping reward with the regularity and positive-generator condition. At zero cost it satisfies the original derivative-convolution inequality (7.6). At positive cost, the corrected integrated identity instead yields strict domination by the zero-shift Gerber–Shiu continuation and nonpositive zero-shift impulse gains. The stronger condition (7.6) is not inferred from the defective positive-cost identity.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Lemma 7.1.

import Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem lemma7_1 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (l b : ℝ) (hb : IsLastBand K 0 W (gerberFunction L q W w) l b)
    (hsub : ∃ x > b, actualBandValue L q K w l b x < optimalValue L .through q K w x) :
    let f := shiftPayoff b (bandProfile K W (gerberFunction L q W w) w l b)
    (K = 0 → IsMixedReward L q W f) ∧
    (0 < K → IsImpulseMixedReward L q K W f) := by
  sorry

end AvramDividend.Penalty2015

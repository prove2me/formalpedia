-- Prove2me | Theorems.hex_01.hex_58.Thm_AvramDividend_Penalty2015_proposition7_2
-- name    : AvramDividend.Penalty2015.proposition7_2
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:22:10.064844+00:00
-- url     : https://prove2.me/theorems/01581b37-acf9-5f49-9405-1b18029ae253
-- title:
--   Proposition 7.2 (Mixed band and waiting values)
-- statement:
--   The strategy that pays dividends at band levels until falling below a, and the strategy that waits without dividends until leaving [a,b], have the shifted Gerber–Shiu representations in Proposition 7.2.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Proposition 7.2.

import Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem proposition7_2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (f : ℝ → ℝ) (hf : IsMixedReward L q W f)
    (a l b : ℝ) (ha : 0 ≤ a) (hb : BandLevels K a l b) (hab : a < b) :
    (∀ x ≥ 0, actualMixedBand L q K f a l b x =
      mixedBandProfile L q K W f a l b x) ∧
    ∀ x ≥ 0, actualWaiting L q K f a b x = waitingProfile L q W f a b x := by
  sorry

end AvramDividend.Penalty2015

-- Prove2me | Theorems.hex_3f.hex_98.Thm_AvramDividend_Penalty2015_corollary9_6
-- name    : AvramDividend.Penalty2015.corollary9_6
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:23:24.963527+00:00
-- url     : https://prove2.me/theorems/3f98e9d2-dd54-5652-a842-f4905ffd8cf9
-- title:
--   Corollary 9.6 (Convex density and severe penalty)
-- statement:
--   For zero transaction cost and a positive last optimal barrier, convexity of the Lévy density and the severe-penalty conditions imply the barrier is globally optimal.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Corollary 9.6.

import Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem corollary9_6 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (b : ℝ) (hb : 0 < b) (hzero : K = 0)
    (hbest : IsLastBand K 0 W (gerberFunction L q W w) b b)
    (ρ : ℝ → ℝ) (hρ : ∀ z < 0, 0 ≤ ρ z)
    (hmeasure : L.ν = volume.withDensity (fun z => if z < 0 then ENNReal.ofReal (ρ z) else 0))
    (hconvex : ConvexOn ℝ (Iio 0) ρ)
    (hsevere : w 0 ≤ actualBandValue L q 0 w 0 0 0 ∧
      ∀ x ≤ 0, ∀ y ≤ 0, w (x + y) - w y ≤ x) :
    ∀ x ≥ 0, actualBandValue L q 0 w b b x = optimalValue L .through q 0 w x := by
  sorry

end AvramDividend.Penalty2015

-- Prove2me | Theorems.hex_16.hex_8d.Thm_AvramDividend_Penalty2015_lemma5_6
-- name    : AvramDividend.Penalty2015.lemma5_6
-- status  : Open
-- author  : @WillR
-- created : 2026-12-01T19:11:31.801833+00:00
-- url     : https://prove2.me/theorems/168df2f3-91c1-5a38-96bc-df7cd2554e24
-- title:
--   Lemma 5.6 (Alternative convolution for the penalty transform)
-- statement:
--   The canonical transform is continuous on the nonnegative half-line and equals the payoff at zero. It has the alternative convolution representation in equation (5.13). The jump-payoff term is integrable on finite intervals and has a finite right limit at zero under bounded variation. The second scale function is defined with the discount factor multiplying the integral of the first scale function, as follows from equations (5.16) and (5.17).
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Lemma 5.6.

import Definitions.hex_45.hex_9b.Def_AvramDividend_Penalty2015_GerberShiu

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology Interval

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem lemma5_6 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPayoff L.ν 0 w) :
    let F := gerberFunction L q W w
    let J := jumpPayoff L.ν w
    ContinuousOn F (Ici 0) ∧ F 0 = w 0 ∧
      (∀ x : ℝ, 0 ≤ x →
        IntervalIntegrable J volume 0 x ∧
          F x = L.σ ^ 2 / 2 * derivWithin w (Iic 0) 0 * W x + w 0 * secondScale q W x -
            (∫ y in (0 : ℝ)..x, W (x - y) * J y)) ∧
      (L.BoundedVariation → ∃ j : ℝ, Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 j)) := by
  sorry

end AvramDividend.Penalty2015

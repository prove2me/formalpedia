-- Prove2me | Theorems.hex_41.hex_14.Thm_AvramDividend_Penalty2015_lemma8_4
-- name    : AvramDividend.Penalty2015.lemma8_4
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:06:59.194544+00:00
-- url     : https://prove2.me/theorems/4114b19b-a5bf-53e6-b49f-389cd67c016d
-- title:
--   Lemma 8.4 (Small-interval exit estimate)
-- statement:
--   Near a positive point at which the candidate is differentiable, its discounted expected exit value differs from its starting value by at most the half-width parameter times an arbitrarily small tolerance plus a constant times the scale function at the full interval width. The constant may depend on the tolerance.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Lemma 8.4.

import Definitions.hex_7a.hex_8c.Def_AvramDividend_Penalty2015_LocalVerification

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem lemma8_4 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (hUV : ¬ L.BoundedVariation) (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w g : ℝ → ℝ) (hw : IsPenalty L.ν w) (hg : IsHJBCandidate L w g)
    (a : ℝ) (ha : 0 < a) (hDiff : DifferentiableAt ℝ g a) :
    ∀ η > 0, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ x ∈ Icc (a - 2 * ε) (a + 2 * ε),
        let X := surplus L x
        let T := exitTime X (Icc (a - 2 * ε) (a + 2 * ε))
        |(∫ ω, discountedPayoff q X g T ω ∂P) - g x| ≤ ε * (η + C * W (4 * ε)) := by
  sorry

end AvramDividend.Penalty2015

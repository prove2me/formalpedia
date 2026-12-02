-- Prove2me | Theorems.hex_38.hex_40.Thm_AvramDividend_Penalty2015_theorem10_3
-- name    : AvramDividend.Penalty2015.theorem10_3
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:24:12.527291+00:00
-- url     : https://prove2.me/theorems/384015eb-bda3-5c60-b430-6cb14c2aadc9
-- title:
--   Theorem 10.3 (Global mixed optimality criterion)
-- statement:
--   Whichever mixed strategy is selected by the stopping-boundary comparison, it is globally optimal if and only if the negative Laplace transform of the associated generator residual above the upper boundary is completely monotone.
--
--   This conditional result retains the original strong mixed-reward hypothesis (7.6). Its derivation from a general positive-fee first band is not supplied by the corrected Lemma 7.1.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Theorem 10.3.

import Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem theorem10_3 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (f : ℝ → ℝ) (hf : IsMixedReward L q W f) :
    let A := mixedAlpha L q K W f
    let B := waitingAlpha L q W f
    ((K = 0 ∨ (0 < K ∧ A ≤ B)) → ∀ l b : ℝ,
      IsLastBand K A.toReal W (shiftedGerber L q W f A.toReal) l b →
      ((∀ x ≥ 0, actualMixedBand L q K f A.toReal l b x = mixedValue L q K f x) ↔
        CompletelyMonotoneAbove (phi L q) (residualTransform L q b
          (mixedBandProfile L q K W f A.toReal l b)))) ∧
    ((0 < K ∧ B < A) → ∀ b : ℝ, IsLastWaiting L q W f B.toReal b →
      ((∀ x ≥ 0, actualWaiting L q K f B.toReal b x = mixedValue L q K f x) ↔
        CompletelyMonotoneAbove (phi L q) (residualTransform L q b
          (waitingProfile L q W f B.toReal b)))) := by
  sorry

end AvramDividend.Penalty2015

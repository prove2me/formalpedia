-- Prove2me | Theorems.hex_27.hex_5f.Thm_AvramDividend_Penalty2015_lemma7_3
-- name    : AvramDividend.Penalty2015.lemma7_3
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:22:35.618337+00:00
-- url     : https://prove2.me/theorems/275fb51c-53fa-50d8-80e5-d3781171ab09
-- title:
--   Lemma 7.3 (Optimal stopping and band boundaries)
-- statement:
--   The mixed reward determines positive stopping boundaries. At zero cost the dividend stopping boundary is finite with attained zero band gain, and the generator is nonpositive below it. With positive cost the waiting boundary is positive and finite with attained zero waiting gain; a finite dividend stopping boundary similarly has attained zero gain. Under unbounded variation the zero-cost continuation band has positive width.
--
--   This conditional result retains the original strong mixed-reward hypothesis (7.6). Its derivation from a general positive-fee first band is not supplied by the corrected Lemma 7.1.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Lemma 7.3.

import Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem lemma7_3 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (f : ℝ → ℝ) (hf : IsMixedReward L q W f) :
    let A := mixedAlpha L q K W f
    let B := waitingAlpha L q W f
    (K = 0 → 0 < A ∧ A < ⊤ ∧
      ∃ l b : ℝ, IsLastBand K A.toReal W (shiftedGerber L q W f A.toReal) l b ∧
        bandGain K W (shiftedGerber L q W f A.toReal) (l - A.toReal) (b - A.toReal) = 0 ∧
        (¬ L.BoundedVariation → A.toReal < b) ∧
        ∀ u ∈ Ioo 0 A.toReal, penaltyGenerator L q 0 f f u ≤ 0) ∧
    (0 < K → 0 < B ∧ B < ⊤ ∧
      (∃ b : ℝ, IsLastWaiting L q W f B.toReal b ∧ waitingGain L q W f B.toReal b = 0) ∧
      (∀ u ∈ Ioo 0 B.toReal, penaltyGenerator L q 0 f f u ≤ 0) ∧
      (A < ⊤ → 0 < A ∧ ∃ l b : ℝ,
        IsLastBand K A.toReal W (shiftedGerber L q W f A.toReal) l b ∧ A.toReal < b ∧
        bandGain K W (shiftedGerber L q W f A.toReal) (l - A.toReal) (b - A.toReal) = 0)) := by
  sorry

end AvramDividend.Penalty2015

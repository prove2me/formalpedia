-- Prove2me | Theorems.hex_35.hex_76.Thm_RefractedLevy2010_Bridges_classicalUpperRestartInner
-- name    : RefractedLevy2010.Bridges.classicalUpperRestartInner
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:17:58.977159+00:00
-- url     : https://prove2.me/theorems/35765fed-ea96-5ab7-ad33-3b6d875b58d2
-- title:
--   Classical upper-exit ratio restarts at the inner lower boundary
-- statement:
--   Split the successful upper exit at the first inner lower passage, then apply the exact whole-path strong Markov law to the remaining exit payoff.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 700000

theorem RefractedLevy2010.Bridges.classicalUpperRestartInner {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous] (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (m t : ℝ) (hm : 0 ≤ m) (ht : 0 < t) :
    let U := baseProcess X 0
    let T := lower U 0
    let H := upper U t
    W m / W (m+t) = W 0 / W t +
      (∫ ω, if T ω < H ω then Real.exp (-q*(T ω).toReal)*W (m+U (T ω).toNNReal ω) else 0 ∂P) / W (m+t)  := by sorry

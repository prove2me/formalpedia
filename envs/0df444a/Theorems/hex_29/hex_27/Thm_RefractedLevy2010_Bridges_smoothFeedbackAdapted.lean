-- Prove2me | Theorems.hex_29.hex_27.Thm_RefractedLevy2010_Bridges_smoothFeedbackAdapted
-- name    : RefractedLevy2010.Bridges.smoothFeedbackAdapted
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:17:02.802425+00:00
-- url     : https://prove2.me/theorems/2927d644-7950-587a-9f9f-21e7d7018d20
-- title:
--   Smooth integral-feedback solutions are adapted to the original driver
-- statement:
--   Cap the driver at the horizon and construct a measurable solution with Picard iteration. Pathwise comparison identifies its value at that horizon with the original feedback solution.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal Topology

open RefractedLevy2010
noncomputable section

theorem RefractedLevy2010.Bridges.smoothFeedbackAdapted {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ x : ℝ) (hδ : 0 ≤ δ)
    (r : ℝ → ℝ) (hr : Continuous r) (hrM : Monotone r)
    (hrB : ∀ z, 0 ≤ r z ∧ r z ≤ 1) (K : ℝ) (hK : 0 ≤ K)
    (hrL : ∀ y z, |r y-r z| ≤ K*|y-z|)
    (U : ℝ → Ω → ℝ) (hU : Measurable (Function.uncurry U))
    (heq : ∀ ω t, 0 ≤ t → U t ω = x + X.X t.toNNReal ω -
      δ * ∫ s in (0 : ℝ)..t, r (U s ω)) :
    ∀ T : ℝ≥0, Measurable[𝓕 T] (U (T : ℝ))  := by sorry

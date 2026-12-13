-- Prove2me | Theorems.hex_26.hex_09.Thm_RefractedLevy2010_Bridges_bvUpperExitBelowThreshold
-- name    : RefractedLevy2010.Bridges.bvUpperExitBelowThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:46:10.692082+00:00
-- url     : https://prove2.me/theorems/26095310-09f7-5944-a153-3ccdcac090a7
-- title:
--   Upper exit from below the refraction threshold, equation (4.10)
-- statement:
--   Follow the classical driver up to the lower or threshold boundary, then restart from the attained threshold.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 650000

theorem RefractedLevy2010.Bridges.bvUpperExitBelowThreshold {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕) (δ b q a x : ℝ)
    (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q)
    (hb : 0 < b) (hba : b ≤ a) (hx : 0 ≤ x) (hxb : x ≤ b)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (p : ℝ → ℝ)
    (hRestart : ∀ (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T) (A : Set Ω),
        MeasurableSet[hT.measurableSpace] A → (∀ ω ∈ A, T ω < ∞) →
        (∫ ω in A, Real.exp (-q*(T ω).toReal) *
          (if upper (fun s => U ((T ω).toNNReal+s)) a ω <
            lower (fun s => U ((T ω).toNNReal+s)) 0 ω then
            Real.exp (-q*(upper (fun s => U ((T ω).toNNReal+s)) a ω).toReal) else 0) ∂P) =
        ∫ ω in A, Real.exp (-q*(T ω).toReal) * p (U (T ω).toNNReal ω) ∂P) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} = W x/W b*p b  := by sorry

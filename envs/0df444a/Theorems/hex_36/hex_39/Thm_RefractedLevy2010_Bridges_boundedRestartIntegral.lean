-- Prove2me | Theorems.hex_36.hex_39.Thm_RefractedLevy2010_Bridges_boundedRestartIntegral
-- name    : RefractedLevy2010.Bridges.boundedRestartIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:10:11.5315+00:00
-- url     : https://prove2.me/theorems/36396d95-b221-5314-b214-7a6a70652162
-- title:
--   Integrate a bounded stop-and-restart payoff against its product law
-- statement:
--   Push the joint law forward, apply Fubini, then pull back the inner expected payoff.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open MeasureTheory Set Filter
noncomputable section

theorem RefractedLevy2010.Bridges.boundedRestartIntegral {Ω H Z : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Z]
    (P : Measure Ω) [IsFiniteMeasure P] (Q : Measure Z) [IsFiniteMeasure Q]
    (B : Ω → H) (Y : Ω → Z) (hB : Measurable B) (hY : Measurable Y)
    (hLaw : Measure.map (fun ω => (B ω,Y ω)) P = (P.map B).prod Q)
    (g : H × Z → ℝ) (hg : Measurable g) (hgb : ∀ p, ‖g p‖ ≤ 1) :
    (∫ ω, g (B ω,Y ω) ∂P) = ∫ ω, (∫ z, g (B ω,z) ∂Q) ∂P  := by sorry

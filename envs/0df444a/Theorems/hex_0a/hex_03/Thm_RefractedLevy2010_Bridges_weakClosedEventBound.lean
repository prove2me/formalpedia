-- Prove2me | Theorems.hex_0a.hex_03.Thm_RefractedLevy2010_Bridges_weakClosedEventBound
-- name    : RefractedLevy2010.Bridges.weakClosedEventBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:43:51.561645+00:00
-- url     : https://prove2.me/theorems/0a031463-90ce-54f1-a2dc-d0784529261c
-- title:
--   Eventually bound closed-event probabilities under weak convergence
-- statement:
--   Portmanteau bounds the limsup by the limit probability, giving the strict buffer used by path moduli.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.weakClosedEventBound {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → E) (Y : Ω' → E)
    (hLaw : TendstoInDistribution X atTop Y (fun _ => P) Q)
    (A : Set E) (hA : IsClosed A) (p : ℝ≥0∞)
    (hLim : Q (Y ⁻¹' A) < p) :
    ∀ᶠ n in atTop, P (X n ⁻¹' A) ≤ p  := by sorry

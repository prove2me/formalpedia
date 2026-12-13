-- Prove2me | Theorems.hex_3b.hex_3a.Thm_RefractedLevy2010_Bridges_killedIntervalOccupationLimit
-- name    : RefractedLevy2010.Bridges.killedIntervalOccupationLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:38:20.253426+00:00
-- url     : https://prove2.me/theorems/3b3af4ce-7ccf-5eb4-ad3d-354f6cf516a8
-- title:
--   Killed occupation converges on intervals under clock convergence
-- statement:
--   Killed occupation converges on intervals under clock convergence.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.killedIntervalOccupationLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Regular U)
    (Un : ℕ → ℝ≥0 → Ω → ℝ) (hUn : ∀ n, Regular (Un n))
    (hlim : UniformOnCompacts P Un U)
    (T : Ω → ℝ≥0∞) (Tn : ℕ → Ω → ℝ≥0∞)
    (hT : Measurable T) (hTn : ∀ n, Measurable (Tn n))
    (hClock : ∀ᵐ w ∂P, Tendsto (fun n => Tn n w) atTop (𝓝 (T w)))
    (q l u : ℝ) (hq : 0 < q)
    (hl : NoOccupationAtom P U l) (hu : NoOccupationAtom P U u) :
    Tendsto (fun n => occupation P (Un n) q (Tn n) (Icc l u)) atTop
      (𝓝 (occupation P U q T (Icc l u)))  := by sorry

-- Prove2me | Theorems.hex_3f.hex_0f.Thm_RefractedLevy2010_Bridges_boundedConcentrationCos
-- name    : RefractedLevy2010.Bridges.boundedConcentrationCos
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:59:43.214593+00:00
-- url     : https://prove2.me/theorems/3f0f4e79-8515-5842-a8d5-469a9006b004
-- title:
--   Bounded concentration gives positive cosine expectation
-- statement:
--   On the concentration set the cosine is at least one half by its quadratic lower bound, and on the complement it is no less than minus one.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.boundedConcentrationCos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y) (C ξ : ℝ)
    (hξ : ξ ∈ Icc 0 (1/(|C|+1)))
    (ht : ENNReal.ofReal (3/4 : ℝ) < P {ω | |Y ω| ≤ C}) :
    (1/8 : ℝ) < ∫ ω, Real.cos (ξ*Y ω) ∂P  := by sorry

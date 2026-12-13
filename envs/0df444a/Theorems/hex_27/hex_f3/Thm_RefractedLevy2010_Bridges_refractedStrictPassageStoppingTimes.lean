-- Prove2me | Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
-- name    : RefractedLevy2010.Bridges.refractedStrictPassageStoppingTimes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:45:43.849555+00:00
-- url     : https://prove2.me/theorems/27f39874-5726-5d8b-aa9c-da90f18e9c7f
-- title:
--   Both strict refraction passage clocks are stopping times
-- statement:
--   Pull rational detection of strictly positive upper crossing back from the canonical path range. The lower crossing is obtained by negation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_a4.hex_b6.Thm_Kyprianou_Ch08_StageB_p2m87ex_first_passage_strict_measurable
import Mathlib.Probability.Process.Stopping

open MeasureTheory Set Filter
open RefractedLevy2010 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.refractedStrictPassageStoppingTimes {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
    (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U) (hR : Regular U) (a : ℝ) :
    IsStoppingTime 𝓕 (fun ω => (upper U a ω : WithTop ℝ≥0)) ∧
    IsStoppingTime 𝓕 (fun ω => (lower U a ω : WithTop ℝ≥0))  := by sorry

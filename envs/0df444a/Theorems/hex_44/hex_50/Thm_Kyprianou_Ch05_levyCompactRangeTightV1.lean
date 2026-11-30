-- Prove2me | Theorems.hex_44.hex_50.Thm_Kyprianou_Ch05_levyCompactRangeTightV1
-- name    : Kyprianou.Ch05.levyCompactRangeTightV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:41:18.645254+00:00
-- url     : https://prove2.me/theorems/4450eb39-d741-4626-8643-ef66a30641f9
-- title:
--   Uniform compact-horizon range bounds outside small measurable events
-- statement:
--   Compact-time ranges of a cadlag Levy process are bounded almost surely. Use measurable dense clamped observations and continuity from above to obtain a measurable exceptional set of arbitrarily small probability outside which the whole compact-time range is uniformly bounded.
-- source:
--   Bretagnolle (1971), Theorem 3; Kyprianou (2006), Exercise 5.9

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyCompactRangeTightV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (T : ℝ≥0) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ (R : ℝ) (B : Set Ω), 0 ≤ R ∧ MeasurableSet B ∧ P B < ε ∧
      (∀ᵐ w ∂P, w ∉ B → ∀ t ∈ Icc 0 T, |X t w| ≤ R) := by sorry

-- Prove2me | Theorems.hex_2d.hex_1b.Thm_Kyprianou_Ch08_StageB_completed_real_levy_sections
-- name    : Kyprianou.Ch08.StageB.completed_real_levy_sections
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:35:18.8643+00:00
-- url     : https://prove2.me/theorems/2d1b7276-7ef8-5dd9-96d0-bd63aa6c7afc
-- title:
--   Real Lévy laws are preserved by completing the sample space
-- statement:
--   Completing the probability space makes every real Lévy coordinate measurable and preserves both the Lévy law and all its marginal laws.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

/-- Completing the sample-space measure preserves the real Lévy
process and every marginal, and makes its sections measurable. -/

theorem Kyprianou.Ch08.StageB.completed_real_levy_sections {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) :
    let C := NullMeasurableSpace Ω P
    let Y : ℝ≥0 → C → ℝ := fun t w => X t w
    (∀ t, Measurable (Y t)) ∧ IsLevyProcess Y P.completion ∧
    (∀ t, P.completion.map (Y t) = P.map (X t)) := by sorry

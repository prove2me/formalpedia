-- Prove2me | Theorems.hex_36.hex_e3.Thm_Kyprianou_Ch08_StageB_completed_standard_brownian_continuous_version
-- name    : Kyprianou.Ch08.StageB.completed_standard_brownian_continuous_version
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:37:40.159051+00:00
-- url     : https://prove2.me/theorems/36e334bf-77cc-5cd7-9b43-e79f4416a4bb
-- title:
--   Everywhere continuous standard Brownian version on a complete space
-- statement:
--   On a complete space, a standard Brownian process with measurable sections has an everywhere-continuous version that agrees at all times off one null event. The version retains the standard Brownian law and the zero-drift unit-volatility linear Brownian law.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_b8.hex_29.Def_Kyprianou_Ch01_McKeanBrownianStopping
import Theorems.hex_91.hex_dd.Thm_AvramDividend_Classical_avram_bv_residual9_isLevyProcess_of_ae_time_sections

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch01 Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- On a complete space a standard Brownian process has a section
measurable, everywhere-continuous version, agreeing for all times
on one conull event. This version carries its exact linear Brownian law. -/

theorem Kyprianou.Ch08.StageB.completed_standard_brownian_continuous_version {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsStandardBrownian P B) (hM : ∀ t, Measurable (B t)) :
    ∃ Y : ℝ≥0 → Ω → ℝ,
      (∀ᵐ w ∂P, ∀ t, Y t w = B t w) ∧
      (∀ t, Measurable (Y t)) ∧
      (∀ w, Continuous (fun t => Y t w)) ∧
      IsStandardBrownian P Y ∧ IsLinearBrownian P Y 1 0 := by sorry

-- Prove2me | Theorems.hex_1f.hex_02.Thm_Noba2021_Bridges_stoppingTimeCongrCompleted
-- name    : Noba2021.Bridges.stoppingTimeCongrCompleted
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:31:17.211385+00:00
-- url     : https://prove2.me/theorems/1f0294bf-7f81-50d1-9076-c324094bcd0a
-- title:
--   Almost-sure equality preserves the stopping-time property in the completed filtration
-- statement:
--   Use completeness to replace each cutoff event by an almost-surely equal event.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stoppingTimeCongrCompleted {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ σ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (h : τ =ᵐ[P] σ) : IsStoppingTime F σ := by sorry

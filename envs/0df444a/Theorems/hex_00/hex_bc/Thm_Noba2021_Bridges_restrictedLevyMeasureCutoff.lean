-- Prove2me | Theorems.hex_00.hex_bc.Thm_Noba2021_Bridges_restrictedLevyMeasureCutoff
-- name    : Noba2021.Bridges.restrictedLevyMeasureCutoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:50:15.681381+00:00
-- url     : https://prove2.me/theorems/00bc0b44-7427-5ce0-95ab-066618bc569b
-- title:
--   Small-jump cutoff preserves the Lévy measure and finite quadratic energy
-- statement:
--   Restrict to a subset of the unit truncation region, retaining zero atom and the Lévy measure moment while making the full second moment finite.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.restrictedLevyMeasureCutoff (ν : Measure ℝ) (hν : IsLevyMeasure ν) (η : ℝ) (hη : η≤1) :
    let S := {z : ℝ | |z|<η}
    IsLevyMeasure (ν.restrict S) ∧ (ν.restrict S) (Ioo (-1:ℝ) 1)ᶜ=0 ∧
      Integrable (fun z : ℝ => z^2) (ν.restrict S) := by sorry

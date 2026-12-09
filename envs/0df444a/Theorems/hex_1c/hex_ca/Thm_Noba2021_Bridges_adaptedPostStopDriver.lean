-- Prove2me | Theorems.hex_1c.hex_ca.Thm_Noba2021_Bridges_adaptedPostStopDriver
-- name    : Noba2021.Bridges.adaptedPostStopDriver
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:16:25.180971+00:00
-- url     : https://prove2.me/theorems/1cca3fbd-f422-5697-825f-24c82fd36c77
-- title:
--   Restarted increments have an adapted chronological càdlàg realization
-- statement:
--   Subtract the bounded stopped value at each chronological time and verify the stopped clock and path identities.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Theorems.hex_82.hex_a7.Thm_Noba2021_Bridges_boundedRightContinuousJointMeasurable
import Theorems.hex_1d.hex_9d.Thm_Noba2021_Bridges_cadlagPathMinusStopped
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.adaptedPostStopDriver {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (hA : Adapted F X) (hC : ∀ ω, IsCadlag (fun t => X t ω))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    let Z (t : ℝ≥0) (ω : Ω) := X t ω-X ((min (t:WithTop ℝ≥0) (τ ω)).untopD 0) ω
    Adapted F Z ∧ (∀ ω, Z 0 ω = 0 ∧ IsCadlag (fun t => Z t ω)) ∧
      (∀ ω (t : ℝ≥0), (t:WithTop ℝ≥0) ≤ τ ω → Z t ω = 0) ∧
      (∀ ω (s : ℝ≥0), τ ω = (s:WithTop ℝ≥0) → ∀ u : ℝ≥0, Z (s+u) ω = X (s+u) ω-X s ω) := by sorry

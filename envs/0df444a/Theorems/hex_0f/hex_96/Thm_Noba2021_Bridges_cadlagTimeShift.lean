-- Prove2me | Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
-- name    : Noba2021.Bridges.cadlagTimeShift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:06:01.736906+00:00
-- url     : https://prove2.me/theorems/0f9656ab-556b-5be1-9635-c7235772b75f
-- title:
--   Restarting a càdlàg path at any finite time preserves càdlàg paths
-- statement:
--   Translate the right and left neighborhood filters and subtract the value at restart.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cadlagTimeShift (X : ℝ≥0 → ℝ) (hX : IsCadlag X) (s : ℝ≥0) :
    let Y (u : ℝ≥0) := X (s+u)-X s
    IsCadlag Y ∧ Y 0 = 0 := by sorry

-- Prove2me | Theorems.hex_23.hex_1f.Thm_Mata2024_Bridges_cadlagLeftLimitsMeasurable
-- name    : Mata2024.Bridges.cadlagLeftLimitsMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:24:34.695096+00:00
-- url     : https://prove2.me/theorems/231f0668-16c6-5887-ae23-4fb278d03a4c
-- title:
--   Cadlag Left Limits Measurable
-- statement:
--   Cadlag Left Limits Measurable. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.cadlagLeftLimitsMeasurable (X : ℝ≥0→ℝ) (hX : IsCadlag X) :
    Measurable X ∧ Measurable (leftLim X) := by sorry

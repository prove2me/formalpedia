-- Prove2me | Theorems.hex_1d.hex_9d.Thm_Noba2021_Bridges_cadlagPathMinusStopped
-- name    : Noba2021.Bridges.cadlagPathMinusStopped
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:08:39.191408+00:00
-- url     : https://prove2.me/theorems/1d9d1e71-a9ad-5c4b-baf8-071e1c38cb5c
-- title:
--   Subtracting a stopped càdlàg path gives the restarted increment path
-- statement:
--   The difference is zero up to the anchor, and the original path minus its anchoring value thereafter.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cadlagPathMinusStopped (X : ℝ≥0 → ℝ) (hX : IsCadlag X) (s : ℝ≥0) :
    let Z (t : ℝ≥0) := X t-X (min t s)
    IsCadlag Z ∧ Z 0 = 0 ∧
      (∀ t ≤ s, Z t = 0) ∧ (∀ t ≥ s, Z t = X t-X s) := by sorry

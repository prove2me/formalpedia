-- Prove2me | Theorems.hex_38.hex_88.Thm_Mata2024_Bridges_rawPathEvaluation
-- name    : Mata2024.Bridges.rawPathEvaluation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:16:25.845459+00:00
-- url     : https://prove2.me/theorems/3888db8c-003f-5264-ae2c-147f4ea2304a
-- title:
--   Raw Path Evaluation
-- statement:
--   Raw Path Evaluation. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.rawPathEvaluation :
    ∃ G : ℝ≥0×(ℝ≥0→ℝ) → ℝ, Measurable G ∧
      ∀ Y : ℝ≥0→ℝ, (∀ t, ContinuousWithinAt Y (Ici t) t) → ∀ t, G (t,Y) = Y t := by sorry

-- Prove2me | Theorems.hex_23.hex_de.Thm_Mata2024_Bridges_rawHazardDiscountEvaluation
-- name    : Mata2024.Bridges.rawHazardDiscountEvaluation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:35:16.206121+00:00
-- url     : https://prove2.me/theorems/23ded43b-45ca-5d9e-a47a-d45f26701850
-- title:
--   Raw Hazard Discount Evaluation
-- statement:
--   Raw Hazard Discount Evaluation. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawHazardDiscountEvaluation {U : Type} [MeasurableSpace U] (k : ℝ≥0×U → ℝ) (hk : Measurable k) :
    Measurable (fun z : ℝ≥0×U =>
      Real.exp (-(∫ s in (0:ℝ)..(z.1:ℝ), k (s.toNNReal,z.2)))) := by sorry

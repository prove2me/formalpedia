-- Prove2me | Theorems.hex_1a.hex_d6.Thm_Noba2021_Bridges_characteristicAtomDeficit
-- name    : Noba2021.Bridges.characteristicAtomDeficit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:48:13.252996+00:00
-- url     : https://prove2.me/theorems/1ad6a204-659d-59de-9589-91c3c0d71745
-- title:
--   Real characteristic deficit bounded by nonzero mass
-- statement:
--   The cosine deficit vanishes at zero and is at most two everywhere.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.characteristicAtomDeficit (μ : Measure ℝ) [IsProbabilityMeasure μ] (ξ : ℝ) :
    1-(charFun μ ξ).re ≤ 2*(μ {z : ℝ | z ≠ 0}).toReal := by sorry

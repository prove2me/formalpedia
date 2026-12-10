-- Prove2me | Theorems.hex_18.hex_06.Thm_Mata2024_hat_properties
-- name    : Mata2024.hat_properties
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:22:22.792904+00:00
-- url     : https://prove2.me/theorems/1806e95b-b80b-59c5-9620-8886bb6f35b4
-- title:
--   Remark 4.4: transition continuation operator
-- statement:
--   The continuation operator maps continuous linear-growth functions to the same class. It is nonexpansive in the uniform difference when that difference is finite.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Remark 4.4 and equation (4.11).

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem hat_properties {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) :
  (∀ f : ℝ → E → ℝ, Bspace f → Bspace (hat S β f)) ∧
    ∀ f h : ℝ → E → ℝ, Bspace f → Bspace h → supDist f h < ⊤ →
      supDist (hat S β f) (hat S β h) ≤ supDist f h := by
  sorry

end Mata2024

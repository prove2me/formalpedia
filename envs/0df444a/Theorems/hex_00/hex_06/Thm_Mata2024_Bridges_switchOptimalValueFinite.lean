-- Prove2me | Theorems.hex_00.hex_06.Thm_Mata2024_Bridges_switchOptimalValueFinite
-- name    : Mata2024.Bridges.switchOptimalValueFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:35:43.762114+00:00
-- url     : https://prove2.me/theorems/00066965-496f-546a-a0dc-db4c88bbe361
-- title:
--   The modulated optimal value is real and has a slope-one upper bound
-- statement:
--   The injection benchmark rules out negative infinity, and the cash envelope bounds optimal value above.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchOptimalValueFinite {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S)
    (β : ℝ) (hβ : 1 < β) (i : E) :
    ∃ C : ℝ, ∀ x ≥ 0,
      switchOpt S β x i = (V S β x i : EReal) ∧ V S β x i ≤ x+C ∧
        ∀ π : Policy Ω, switchAdmissible S i x π → switchNPV S i π.L < ⊤ := by sorry

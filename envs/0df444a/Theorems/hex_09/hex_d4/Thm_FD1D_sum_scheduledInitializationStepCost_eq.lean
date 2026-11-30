-- Prove2me | Theorems.hex_09.hex_d4.Thm_FD1D_sum_scheduledInitializationStepCost_eq
-- name    : FD1D.sum_scheduledInitializationStepCost_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:59:30.721128+00:00
-- url     : https://prove2.me/theorems/09d4c00e-f2ab-5c8d-a592-2172c16e4ae9
-- title:
--   FD1 D: sum scheduled Initialization Step Cost eq
-- statement:
--   The pathwise schedule cost is independent of replenishment outcomes.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L279-L286
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L279-L286

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.sum_scheduledInitializationStepCost_eq {L m : ℕ}
    (initial : RefreshSupply L m)
    (R : ReplenishmentCoordinates L m)
    (ω : DyadicAssignment L m)
    (demand : Fin m → ℝ) :
    ∑ j, scheduledInitializationStepCost initial R ω demand j =
      initializationMatchingCost initial demand := by sorry

-- Prove2me | Theorems.hex_04.hex_66.Thm_FD1D_V5_Dynamics_statePotential_le_log_one_add_two_mul_div
-- name    : FD1D.V5.Dynamics.statePotential_le_log_one_add_two_mul_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:04.151242+00:00
-- url     : https://prove2.me/theorems/046681b6-a19c-50a4-b81d-f5f8b3cef720
-- title:
--   Dynamics: state Potential le log one add two mul div
-- statement:
--   The Dynamics construction uses the state Potential le log one add two mul div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L491-L506
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L491-L506

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.statePotential_le_log_one_add_two_mul_div
    (a : ℝ) (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m) :
    statePotential a x ≤
      Real.log (1 + 2 * (m : ℝ) / a) := by sorry

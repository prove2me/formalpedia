-- Prove2me | Theorems.hex_48.hex_1e.Thm_FD1D_V5_Dynamics_kernel_drift_eq_stateDrift_sub_stateRemainder
-- name    : FD1D.V5.Dynamics.kernel_drift_eq_stateDrift_sub_stateRemainder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:49:31.419457+00:00
-- url     : https://prove2.me/theorems/481e4d7b-8a85-5eeb-be9e-ac6233621795
-- title:
--   Dynamics: kernel drift eq state Drift sub state Remainder
-- statement:
--   The Dynamics construction uses the kernel drift eq state Drift sub state Remainder property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L340-L355
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L340-L355

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_7c.hex_90.Thm_FD1D_HierarchicalDynamics_kernel_drift_eq_stateDrift_sub_stateRemainder

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.kernel_drift_eq_stateDrift_sub_stateRemainder
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    ∑ y, kernel a ha hm x y *
        (statePotential a y - statePotential a x) =
      stateDrift a x - stateRemainder a x := by sorry

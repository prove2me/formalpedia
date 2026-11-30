-- Prove2me | Theorems.hex_14.hex_96.Thm_FD1D_V5_Dynamics_configured_transition_eq_kernel
-- name    : FD1D.V5.Dynamics.configured_transition_eq_kernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:06:12.768763+00:00
-- url     : https://prove2.me/theorems/1496211e-625d-59cc-b47c-28a7e31f415b
-- title:
--   Dynamics: configured transition eq kernel
-- statement:
--   Selecting a leaf by the demand coordinate and adding an independent uniform
--   arrival leaf produces exactly the v5 finite count transition.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L399-L415
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L399-L415

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_2b.hex_4d.Def_FD1D_UniformArrival
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5 FD1D.V5.Dynamics
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.configured_transition_eq_kernel
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (C : SupplyConfiguration L m)
    (y : InventoryState (DyadicNode L) m) :
    (∑ deleted, ∑ arrived,
      if InventoryState.move C.countState deleted arrived = y then
        ((stateDyadicMass a C.countState).selectedIndexLaw
          (stateDyadicMass_isProbability a ha hm C.countState)).mass deleted *
          (1 / Fintype.card (DyadicNode L) : ℝ)
      else 0) =
      kernel a ha hm C.countState y := by sorry

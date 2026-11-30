-- Prove2me | Theorems.hex_22.hex_41.Thm_FD1D_V5_Dynamics_kernel_move_pos
-- name    : FD1D.V5.Dynamics.kernel_move_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:04:15.134402+00:00
-- url     : https://prove2.me/theorems/22413725-3c96-5fa5-a140-1c330f433fcf
-- title:
--   Dynamics: kernel move pos
-- statement:
--   The Dynamics construction uses the kernel move pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L79-L85
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L79-L85

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_ca.hex_93.Thm_FD1D_DeletionRule_kernel_move_pos
import Theorems.hex_ee.hex_39.Thm_FD1D_HierarchicalDynamics_kernel_move_pos

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.kernel_move_pos
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {deleted arrived : DyadicNode L} (hdeleted : 0 < x.1 deleted) :
    0 < kernel a ha hm x
      (InventoryState.move x deleted arrived) := by sorry

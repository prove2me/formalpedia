-- Prove2me | Theorems.hex_34.hex_92.Thm_FD1D_V5_Dynamics_kernel_expected_globalPotentialChange
-- name    : FD1D.V5.Dynamics.kernel_expected_globalPotentialChange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:44:26.047306+00:00
-- url     : https://prove2.me/theorems/3492358d-8116-50e7-adaa-3f2806045fd9
-- title:
--   Dynamics: kernel expected global Potential Change
-- statement:
--   The Dynamics construction uses the kernel expected global Potential Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L280-L338
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L280-L338

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_9d.hex_f5.Thm_FD1D_HierarchicalDynamics_kernel_expected_globalPotentialChange

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.kernel_expected_globalPotentialChange
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    ∑ y, kernel a ha hm x y *
        (statePotential a y - statePotential a x) =
      expectedGlobalPotentialChange L (a / 2)
        (countLabel x) (deletionLabel a x) := by sorry

-- Prove2me | Theorems.hex_0c.hex_92.Thm_FD1D_V5_Dynamics_stateRemainder_bounds
-- name    : FD1D.V5.Dynamics.stateRemainder_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:30:38.781326+00:00
-- url     : https://prove2.me/theorems/0c920d1f-1365-49f4-884a-fe27e31698c4
-- title:
--   Dynamics: state Remainder bounds
-- statement:
--   The Dynamics construction uses the state Remainder bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L473-L483
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L473-L483

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_5f.hex_3f.Thm_FD1D_HierarchicalDynamics_stateRemainder_bounds

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.stateRemainder_bounds
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    0 ≤ stateRemainder a x ∧
      stateRemainder a x ≤
        ∑ d ∈ Finset.range L, stateRateEnergy a x (d + 1) ∧
      (∑ d ∈ Finset.range L, stateRateEnergy a x (d + 1)) ≤
        (L : ℝ) * stateRateEnergy a x L := by sorry

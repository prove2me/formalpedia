-- Prove2me | Theorems.hex_19.hex_c4.Thm_FD1D_V5_Dynamics_selectedDeletedLeaf_count_pos
-- name    : FD1D.V5.Dynamics.selectedDeletedLeaf_count_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:52:23.700049+00:00
-- url     : https://prove2.me/theorems/19c443f9-2a5a-55c4-8a63-8775ac0f11fa
-- title:
--   Dynamics: selected Deleted Leaf count pos
-- statement:
--   The selected concrete slot certifies that its old leaf is occupied.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L264-L271
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L264-L271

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

theorem FD1D.V5.Dynamics.selectedDeletedLeaf_count_pos
    (a : ℝ) (C : SupplyConfiguration L m) (fallback : Fin m) (u : ℝ) :
    0 < C.countState.1 (selectedDeletedLeaf a C fallback u) := by sorry

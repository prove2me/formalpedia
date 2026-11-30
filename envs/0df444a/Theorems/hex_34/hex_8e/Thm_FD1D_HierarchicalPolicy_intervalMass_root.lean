-- Prove2me | Theorems.hex_34.hex_8e.Thm_FD1D_HierarchicalPolicy_intervalMass_root
-- name    : FD1D.HierarchicalPolicy.intervalMass_root
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:27:32.264593+00:00
-- url     : https://prove2.me/theorems/348e6108-d7c3-5027-a83a-005a1fd2a797
-- title:
--   Hierarchical Policy: interval Mass root
-- statement:
--   The Hierarchical Policy construction uses the interval Mass root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L114-L116
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L114-L116

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}

theorem FD1D.HierarchicalPolicy.intervalMass_root :
    intervalMass 0 dyadicRoot = 1 := by sorry

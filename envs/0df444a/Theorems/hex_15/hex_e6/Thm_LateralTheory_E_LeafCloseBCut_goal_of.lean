-- Prove2me | Theorems.hex_15.hex_e6.Thm_LateralTheory_E_LeafCloseBCut_goal_of
-- name    : LateralTheory.E.LeafCloseBCut.goal_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:04:22.773692+00:00
-- url     : https://prove2.me/theorems/15e661de-96f7-54cc-af72-ff529b741ddc
-- title:
--   Leaf Close BCut: goal of
-- statement:
--   The Leaf Close BCut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCloseBCut.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCloseBCut.lean#L15-L25

import Definitions.hex_15.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadVCut
import Definitions.hex_21.hex_8e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCloseBCut
import Theorems.hex_e0.hex_fd.Thm_LateralTheory_E_E4_goal_of
import Theorems.hex_17.hex_05.Thm_LateralTheory_E_LeafGeoCut_goal_of
import Theorems.hex_7f.hex_a7.Thm_LateralTheory_E_LeafGeoVCut_goal_of
import Theorems.hex_33.hex_2e.Thm_LateralTheory_E_LeafSpreadVCut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafCloseBCut

theorem LateralTheory.E.LeafCloseBCut.goal_of (h1 : LeafProjModel) (h2 : LeafDimOpen) : LateralTheory.E.LeafSpreadVCut.LeafCloseB := by sorry

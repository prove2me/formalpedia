-- Prove2me | Theorems.hex_01.hex_3c.Thm_LateralTheory_E_StalkVanishing_goal_of
-- name    : LateralTheory.E.StalkVanishing.goal_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:39:35.742269+00:00
-- url     : https://prove2.me/theorems/013c9fd4-0811-56e0-b000-e3b3760fc9bb
-- title:
--   Stalk Vanishing: goal of
-- statement:
--   The Stalk Vanishing construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkVanishing.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkVanishing.lean#L10-L15

import Definitions.hex_fb.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanStalk
import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
import Definitions.hex_ce.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_StalkVanishing
import Theorems.hex_e0.hex_fd.Thm_LateralTheory_E_E4_goal_of
import Theorems.hex_ca.hex_92.Thm_LateralTheory_E_EtaleTopologySheaves_goal_of
import Theorems.hex_b0.hex_bd.Thm_LateralTheory_E_LeafDegCut_goal_of
import Theorems.hex_f3.hex_a3.Thm_LateralTheory_E_LeafGhostCut_goal_of
import Theorems.hex_29.hex_b3.Thm_LateralTheory_E_LeafGhostRelCut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.StalkVanishing
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut

theorem LateralTheory.E.StalkVanishing.goal_of (hN : LateralTheory.E.SecondDegreeKilling.Nbhd.LeafKillNbhd) : LateralTheory.E.LeafVan0Pf.LeafVanStalk := by sorry

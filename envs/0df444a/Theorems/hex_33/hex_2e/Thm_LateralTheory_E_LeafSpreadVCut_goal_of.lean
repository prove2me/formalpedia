-- Prove2me | Theorems.hex_33.hex_2e.Thm_LateralTheory_E_LeafSpreadVCut_goal_of
-- name    : LateralTheory.E.LeafSpreadVCut.goal_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:58:50.628165+00:00
-- url     : https://prove2.me/theorems/332e6248-4a54-5bb0-9cdb-2af6b49fa789
-- title:
--   Leaf Spread VCut: goal of
-- statement:
--   The Leaf Spread VCut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadVCut.lean#L58-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadVCut.lean#L58-L80

import Definitions.hex_61.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeoVCut
import Definitions.hex_15.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadVCut
import Theorems.hex_e0.hex_fd.Thm_LateralTheory_E_E4_goal_of
import Theorems.hex_17.hex_05.Thm_LateralTheory_E_LeafGeoCut_goal_of
import Theorems.hex_7f.hex_a7.Thm_LateralTheory_E_LeafGeoVCut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadVCut

theorem LateralTheory.E.LeafSpreadVCut.goal_of (hD : LeafDescendV) (hB : LeafCloseB) (hE : LeafExtendY) : LateralTheory.E.LeafGeoVCut.LeafSpreadV := by sorry

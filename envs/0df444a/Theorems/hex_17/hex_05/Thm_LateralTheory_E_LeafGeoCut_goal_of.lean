-- Prove2me | Theorems.hex_17.hex_05.Thm_LateralTheory_E_LeafGeoCut_goal_of
-- name    : LateralTheory.E.LeafGeoCut.goal_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:19.786425+00:00
-- url     : https://prove2.me/theorems/1705d680-f33e-5cc8-a2f6-c4fa2dd55f58
-- title:
--   Leaf Geo Cut: goal of
-- statement:
--   The Leaf Geo Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGeoCut.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGeoCut.lean#L32-L40

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_e8.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeoCut
import Theorems.hex_e0.hex_fd.Thm_LateralTheory_E_E4_goal_of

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafGeoCut

theorem LateralTheory.E.LeafGeoCut.goal_of (hV : LeafGeoV) (hC : LeafClosed) (hB : LeafBdry) : LateralTheory.E.E4.LeafGeo := by sorry

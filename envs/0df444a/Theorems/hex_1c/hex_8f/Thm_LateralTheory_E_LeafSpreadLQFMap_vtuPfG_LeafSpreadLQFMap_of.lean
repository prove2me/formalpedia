-- Prove2me | Theorems.hex_1c.hex_8f.Thm_LateralTheory_E_LeafSpreadLQFMap_vtuPfG_LeafSpreadLQFMap_of
-- name    : LateralTheory.E.LeafSpreadLQFMap_vtuPfG.LeafSpreadLQFMap_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:14:11.541552+00:00
-- url     : https://prove2.me/theorems/1c8f2696-7f0b-5ae9-8d95-cc258258fe05
-- title:
--   Leaf Spread LQFMap vtu Pf G: Leaf Spread LQFMap of
-- statement:
--   The Leaf Spread LQFMap vtu Pf G construction uses the Leaf Spread LQFMap of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadLQFMapVtuPfG.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadLQFMapVtuPfG.lean#L7-L9

import Definitions.hex_2d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutLocallyQuasiFinite
import Definitions.hex_51.hex_38.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadLQFMapVtuPfG
import Theorems.hex_2b.hex_2f.Thm_LateralTheory_E_SpreadingOutLocallyQuasiFinite_LeafSpreadLQFMap_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadLQFMap_vtuPfG
open LateralTheory.E.SpreadingOutLocallyQuasiFinite

theorem LateralTheory.E.LeafSpreadLQFMap_vtuPfG.LeafSpreadLQFMap_of (hD : LeafQFAtDescend) (hO : LeafOpenSpread) :
    LateralTheory.E.SpreadingOutQuasiFiniteness.LeafSpreadLQFMap := by sorry

-- Prove2me | Theorems.hex_2b.hex_2f.Thm_LateralTheory_E_SpreadingOutLocallyQuasiFinite_LeafSpreadLQFMap_of
-- name    : LateralTheory.E.SpreadingOutLocallyQuasiFinite.LeafSpreadLQFMap_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:10:58.911599+00:00
-- url     : https://prove2.me/theorems/2b2f7e9e-199e-5c3e-b69e-9220fbe4526d
-- title:
--   Spreading Out Locally Quasi Finite: Leaf Spread LQFMap of
-- statement:
--   The Spreading Out Locally Quasi Finite construction uses the Leaf Spread LQFMap of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpreadingOutLocallyQuasiFinite.lean#L34-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpreadingOutLocallyQuasiFinite.lean#L34-L50

import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
import Definitions.hex_2d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutLocallyQuasiFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
open LateralTheory LateralTheory.E LateralTheory.E.SpreadingOutLocallyQuasiFinite

theorem LateralTheory.E.SpreadingOutLocallyQuasiFinite.LeafSpreadLQFMap_of (hBC : LeafQFAtBaseChange) (hD : LeafQFAtDescend) (hO : LeafOpenSpread) :
    LateralTheory.E.SpreadingOutQuasiFiniteness.LeafSpreadLQFMap := by sorry

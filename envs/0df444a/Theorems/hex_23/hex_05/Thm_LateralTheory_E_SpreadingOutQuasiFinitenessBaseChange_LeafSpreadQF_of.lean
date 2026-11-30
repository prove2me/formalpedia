-- Prove2me | Theorems.hex_23.hex_05.Thm_LateralTheory_E_SpreadingOutQuasiFinitenessBaseChange_LeafSpreadQF_of
-- name    : LateralTheory.E.SpreadingOutQuasiFinitenessBaseChange.LeafSpreadQF_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:15:05.373776+00:00
-- url     : https://prove2.me/theorems/2305c37b-f46a-5139-9254-753f99a3db54
-- title:
--   Spreading Out Quasi Finiteness Base Change: Leaf Spread QF of
-- statement:
--   The Spreading Out Quasi Finiteness Base Change construction uses the Leaf Spread QF of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpreadingOutQuasiFinitenessBaseChange.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpreadingOutQuasiFinitenessBaseChange.lean#L46-L49

import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
import Definitions.hex_4f.hex_6c.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFinitenessBaseChange
import Theorems.hex_7f.hex_44.Thm_LateralTheory_E_SpreadingOutQuasiFiniteness_LeafSpreadQF_of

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
open LateralTheory LateralTheory.E LateralTheory.E.SpreadingOutQuasiFinitenessBaseChange

theorem LateralTheory.E.SpreadingOutQuasiFinitenessBaseChange.LeafSpreadQF_of (hSep : LateralTheory.E.LeafSpreadProperPf.LeafSpreadSeparated)
    (hSm : LateralTheory.E.SpreadingOutQuasiFiniteness.LeafSpreadSmooth1) (hG : LateralTheory.E.SpreadingOutQuasiFiniteness.LeafSpreadLQFGraph)
    (hM : LateralTheory.E.SpreadingOutQuasiFiniteness.LeafSpreadLQFMap) : LateralTheory.E.QuasiFiniteDescent.LeafSpreadQF := by sorry

-- Prove2me | Theorems.hex_2b.hex_b4.Thm_LateralTheory_E_LeafPtWPf_closedLift
-- name    : LateralTheory.E.LeafPtWPf.closedLift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:00:06.617143+00:00
-- url     : https://prove2.me/theorems/2bb4a4ce-7e5a-56ad-b81d-a97692c8aadd
-- title:
--   Leaf Pt WPf: closed Lift
-- statement:
--   The Leaf Pt WPf construction uses the closed Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ClosedPointLifts/ClosedLift.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ClosedPointLifts/ClosedLift.lean#L8-L29

import Definitions.hex_64.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_ClosedPointLifts_ProperBaseChangeClosedFiberStrictlyHenselianEqui
import Definitions.hex_5a.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_ClosedPointLifts_ClosedLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafPtWPf

theorem LateralTheory.E.LeafPtWPf.closedLift : LeafClosedLift := by sorry

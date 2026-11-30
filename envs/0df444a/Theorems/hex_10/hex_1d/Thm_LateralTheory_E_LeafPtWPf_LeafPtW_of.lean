-- Prove2me | Theorems.hex_10.hex_1d.Thm_LateralTheory_E_LeafPtWPf_LeafPtW_of
-- name    : LateralTheory.E.LeafPtWPf.LeafPtW_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:56:05.85634+00:00
-- url     : https://prove2.me/theorems/101dbd50-035e-570a-89ea-d3d88a253488
-- title:
--   Leaf Pt WPf: Leaf Pt W of
-- statement:
--   The Leaf Pt WPf construction uses the Leaf Pt W of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ClosedPointLifts/ProperBaseChangeClosedFiberStrictlyHenselianEqui.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ClosedPointLifts/ProperBaseChangeClosedFiberStrictlyHenselianEqui.lean#L23-L35

import Definitions.hex_2f.hex_64.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling
import Definitions.hex_64.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_ClosedPointLifts_ProperBaseChangeClosedFiberStrictlyHenselianEqui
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafPtWPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.SecondDegreeKilling

theorem LateralTheory.E.LeafPtWPf.LeafPtW_of (hZ : LeafHrelZero) (hL : LeafClosedLift) (hE : ProperBaseChangeClosedFiberStrictlyHenselianEquivalence) : LateralTheory.E.SecondDegreeKilling.LeafPtW := by sorry

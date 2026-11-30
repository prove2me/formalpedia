-- Prove2me | Theorems.hex_34.hex_00.Thm_LateralTheory_E_StrictHenselianPoint_LeafSHPt_of
-- name    : LateralTheory.E.StrictHenselianPoint.LeafSHPt_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:12:50.329968+00:00
-- url     : https://prove2.me/theorems/3400ecfb-c6d5-4a47-bfaa-5800937d511d
-- title:
--   Strict Henselian Point: Leaf SHPt of
-- statement:
--   The Strict Henselian Point construction uses the Leaf SHPt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHPtOf.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHPtOf.lean#L36-L37

import Definitions.hex_07.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHPtPf
import Definitions.hex_96.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHPtOf
import Theorems.hex_66.hex_d9.Thm_LateralTheory_E_LeafSHPtPf_LeafSHPt_of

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
open LateralTheory LateralTheory.E LateralTheory.E.StrictHenselianPoint
open LateralTheory.E.E4 LateralTheory.E.LeafDegCut LateralTheory.E.LeafSHPtPf

theorem LateralTheory.E.StrictHenselianPoint.LeafSHPt_of (hN : LateralTheory.E.LeafSHPtPf.LeafSHNb) : LateralTheory.E.LeafInj0VPf.LeafSHPt := by sorry

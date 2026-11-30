-- Prove2me | Theorems.hex_42.hex_31.Thm_LateralTheory_E_LeafDimOpenPf_LeafDimOpen_of
-- name    : LateralTheory.E.LeafDimOpenPf.LeafDimOpen_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:53:45.007228+00:00
-- url     : https://prove2.me/theorems/42315536-7801-4e91-b226-eeb66f1271c0
-- title:
--   Leaf Dim Open Pf: Leaf Dim Open of
-- statement:
--   The Leaf Dim Open Pf construction uses the Leaf Dim Open of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDimOpenPf.lean#L30-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDimOpenPf.lean#L30-L56

import Definitions.hex_21.hex_8e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCloseBCut
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_31.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafDimOpenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory LateralTheory.E.E4 Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafDimOpenPf

theorem LateralTheory.E.LeafDimOpenPf.LeafDimOpen_of : LateralTheory.E.LeafCloseBCut.LeafDimOpen := by sorry

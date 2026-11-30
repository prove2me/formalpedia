-- Prove2me | Theorems.hex_04.hex_bb.Thm_LateralTheory_CohomologicalPurity_Thom_LeafTailRep0_of
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafTailRep0_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:49:02.245123+00:00
-- url     : https://prove2.me/theorems/04bb458b-45e7-5467-ab0a-065a09ba864d
-- title:
--   Thom: Leaf Tail Rep0 of
-- statement:
--   The Thom construction uses the Leaf Tail Rep0 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTailRep0OfVec.lean#L82-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTailRep0OfVec.lean#L82-L82

import Definitions.hex_bb.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRepPf
import Definitions.hex_db.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRep0OfVec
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.LeafTailRep0_of (hP : LeafRepPt) : LeafTailRep0 := by sorry

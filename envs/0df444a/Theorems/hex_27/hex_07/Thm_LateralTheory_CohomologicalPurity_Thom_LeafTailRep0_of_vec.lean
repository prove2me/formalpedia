-- Prove2me | Theorems.hex_27.hex_07.Thm_LateralTheory_CohomologicalPurity_Thom_LeafTailRep0_of_vec
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafTailRep0_of_vec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:49:06.386105+00:00
-- url     : https://prove2.me/theorems/270772d4-bc2a-594c-a2d1-e78f1410f740
-- title:
--   Thom: Leaf Tail Rep0 of vec
-- statement:
--   The Thom construction uses the Leaf Tail Rep0 of vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTailRep0OfVec.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTailRep0OfVec.lean#L33-L44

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

theorem LateralTheory.CohomologicalPurity.Thom.LeafTailRep0_of_vec (hV : LeafRepVec) : LeafTailRep0 := by sorry

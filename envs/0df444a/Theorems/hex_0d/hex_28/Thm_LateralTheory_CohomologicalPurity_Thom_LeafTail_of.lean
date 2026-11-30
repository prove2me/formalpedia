-- Prove2me | Theorems.hex_0d.hex_28.Thm_LateralTheory_CohomologicalPurity_Thom_LeafTail_of
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafTail_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:49.219629+00:00
-- url     : https://prove2.me/theorems/0d286d06-830a-57f6-88a1-f8862d663c3f
-- title:
--   Thom: Leaf Tail of
-- statement:
--   The Thom construction uses the Leaf Tail of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTailPf.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTailPf.lean#L34-L41

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_0e.hex_15.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailPf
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

theorem LateralTheory.CohomologicalPurity.Thom.LeafTail_of (hRep : LeafTailRep) (hH : LeafHtpy) : LeafTail := by sorry

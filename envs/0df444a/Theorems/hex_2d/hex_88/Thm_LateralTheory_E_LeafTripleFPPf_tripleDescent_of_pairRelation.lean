-- Prove2me | Theorems.hex_2d.hex_88.Thm_LateralTheory_E_LeafTripleFPPf_tripleDescent_of_pairRelation
-- name    : LateralTheory.E.LeafTripleFPPf.tripleDescent_of_pairRelation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:00:40.056538+00:00
-- url     : https://prove2.me/theorems/2d88bc31-30ab-538f-85a6-d29601625115
-- title:
--   Leaf Triple FPPf: triple Descent of pair Relation
-- statement:
--   The Leaf Triple FPPf construction uses the triple Descent of pair Relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTripleFPPf.lean#L35-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTripleFPPf.lean#L35-L53

import Definitions.hex_12.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendFPPf
import Definitions.hex_6a.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafTripleFPPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafDescendFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafTripleFPPf

theorem LateralTheory.E.LeafTripleFPPf.tripleDescent_of_pairRelation (hR : LeafPairRel) : LeafTripleFP := by sorry

-- Prove2me | Theorems.hex_47.hex_77.Thm_LateralTheory_E_LeafGlueTwoPf_LeafGlueTwo_of
-- name    : LateralTheory.E.LeafGlueTwoPf.LeafGlueTwo_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:08:27.936259+00:00
-- url     : https://prove2.me/theorems/477788dc-c430-5022-97f3-efaa6c5c0b6c
-- title:
--   Leaf Glue Two Pf: Leaf Glue Two of
-- statement:
--   The Leaf Glue Two Pf construction uses the Leaf Glue Two of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueTwoPf.lean#L15-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueTwoPf.lean#L15-L68

import Definitions.hex_74.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjGluePf
import Definitions.hex_0f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GlueModelsOverSubfield
import Definitions.hex_c7.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueTwoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf GlobalTheory.GlueModels
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueTwoPf
set_option backward.isDefEq.respectTransparency false

theorem LateralTheory.E.LeafGlueTwoPf.LeafGlueTwo_of (hF : LeafPushoutFP) : LeafGlueTwo := by sorry

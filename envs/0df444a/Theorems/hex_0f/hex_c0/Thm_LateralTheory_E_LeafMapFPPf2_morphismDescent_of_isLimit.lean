-- Prove2me | Theorems.hex_0f.hex_c0.Thm_LateralTheory_E_LeafMapFPPf2_morphismDescent_of_isLimit
-- name    : LateralTheory.E.LeafMapFPPf2.morphismDescent_of_isLimit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:16:55.296994+00:00
-- url     : https://prove2.me/theorems/0fc08018-98d0-4a5c-abc0-095a920cc2fe
-- title:
--   Leaf Map FPPf2: morphism Descent of is Limit
-- statement:
--   The Leaf Map FPPf2 construction uses the morphism Descent of is Limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DgMapIsPullback.lean#L34-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DgMapIsPullback.lean#L34-L34

import Definitions.hex_1e.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_LeafMapFPPf
import Definitions.hex_d8.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_DgMapIsPullback
import Theorems.hex_b0.hex_bc.Thm_LateralTheory_E_LeafMapFPPf_morphismDescent_of_isLimit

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
  LateralTheory.E.LeafDescendFPPf LateralTheory.E.LeafPairFPPf LateralTheory.E.LeafMapFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafMapFPPf2

theorem LateralTheory.E.LeafMapFPPf2.morphismDescent_of_isLimit (hL : LeafLimFP) : LeafMapFP := by sorry

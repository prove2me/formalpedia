-- Prove2me | Theorems.hex_16.hex_ae.Thm_LateralTheory_E_LeafObjFPPf_objectDescent_of_affineDescent
-- name    : LateralTheory.E.LeafObjFPPf.objectDescent_of_affineDescent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:24.655423+00:00
-- url     : https://prove2.me/theorems/16ae561a-c4a5-5e27-9f84-a35e37b66cba
-- title:
--   Leaf Obj FPPf: object Descent of affine Descent
-- statement:
--   The Leaf Obj FPPf construction uses the object Descent of affine Descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafObjFPPf.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafObjFPPf.lean#L25-L28

import Definitions.hex_12.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendFPPf
import Definitions.hex_3f.hex_b2.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjFPPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafObjFPPf

theorem LateralTheory.E.LeafObjFPPf.objectDescent_of_affineDescent (hA : LeafObjAff) (hG : LeafObjGlue) (hI : LeafQCQSInduct) : LeafObjFP := by sorry

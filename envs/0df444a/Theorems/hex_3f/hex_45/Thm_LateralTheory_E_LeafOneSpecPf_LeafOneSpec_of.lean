-- Prove2me | Theorems.hex_3f.hex_45.Thm_LateralTheory_E_LeafOneSpecPf_LeafOneSpec_of
-- name    : LateralTheory.E.LeafOneSpecPf.LeafOneSpec_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:35.610248+00:00
-- url     : https://prove2.me/theorems/3f4544a8-9e3b-5c28-8dc7-0489f3ac2a13
-- title:
--   Leaf One Spec Pf: Leaf One Spec of
-- statement:
--   The Leaf One Spec Pf construction uses the Leaf One Spec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOneSpecPf.lean#L84-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOneSpecPf.lean#L84-L94

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_e5.hex_0c.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationNaturalInRestriction
import Definitions.hex_16.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneSpecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafOneSpecPf
open LateralTheory.E.CupProductRingLaws

theorem LateralTheory.E.LeafOneSpecPf.LeafOneSpec_of (hA : LeafOneExists) (hP : LeafPrimCover) : LeafOneSpec := by sorry

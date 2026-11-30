-- Prove2me | Theorems.hex_42.hex_97.Thm_LateralTheory_E_PointEvaluationWitness_LeafPtW_of
-- name    : LateralTheory.E.PointEvaluationWitness.LeafPtW_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:04:54.931426+00:00
-- url     : https://prove2.me/theorems/4297ff32-d51c-524f-b60c-67d9c8272439
-- title:
--   Point Evaluation Witness: Leaf Pt W of
-- statement:
--   The Point Evaluation Witness construction uses the Leaf Pt W of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PointEvaluationWitness.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PointEvaluationWitness.lean#L87-L88

import Definitions.hex_5a.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_ClosedPointLifts_ClosedLift
import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeZeroPf
import Definitions.hex_49.hex_d6.Def_Development_EtaleCohomology_EtaleSheaves_PointEvaluationWitness
import Theorems.hex_10.hex_1d.Thm_LateralTheory_E_LeafPtWPf_LeafPtW_of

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
open LateralTheory LateralTheory.E LateralTheory.E.PointEvaluationWitness
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.SecondDegreeKilling LateralTheory.E.LeafPtWPf

theorem LateralTheory.E.PointEvaluationWitness.LeafPtW_of : LateralTheory.E.SecondDegreeKilling.LeafPtW := by sorry

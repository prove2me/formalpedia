-- Prove2me | Theorems.hex_07.hex_d8.Thm_LateralTheory_E_PointEvaluationWitness_eqv_of_square
-- name    : LateralTheory.E.PointEvaluationWitness.eqv_of_square
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:04:27.928229+00:00
-- url     : https://prove2.me/theorems/07d88364-7e2a-5a91-b840-f11d8bba1d31
-- title:
--   Point Evaluation Witness: eqv of square
-- statement:
--   The Point Evaluation Witness construction uses the eqv of square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PointEvaluationWitness.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PointEvaluationWitness.lean#L18-L26

import Definitions.hex_5a.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_ClosedPointLifts_ClosedLift
import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeZeroPf
import Definitions.hex_49.hex_d6.Def_Development_EtaleCohomology_EtaleSheaves_PointEvaluationWitness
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

theorem LateralTheory.E.PointEvaluationWitness.eqv_of_square {R : Type} [CommRing R] {Z X Z0 X0 : Spc} (f : Z ⟶ X) (a : Z0 ⟶ Z) (g : Z0 ⟶ X0) (b : X0 ⟶ X)
    [IsIso g] (w : a ≫ f = g ≫ b) (F : Shv R) (ha : Eqv R a F) (hb : Eqv R b F) : Eqv R f F := by sorry

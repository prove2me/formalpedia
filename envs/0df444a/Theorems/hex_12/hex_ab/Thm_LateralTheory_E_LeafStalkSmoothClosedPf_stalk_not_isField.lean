-- Prove2me | Theorems.hex_12.hex_ab.Thm_LateralTheory_E_LeafStalkSmoothClosedPf_stalk_not_isField
-- name    : LateralTheory.E.LeafStalkSmoothClosedPf.stalk_not_isField
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:57:41.629116+00:00
-- url     : https://prove2.me/theorems/12abb0e5-7b43-59de-881b-c2d442998d95
-- title:
--   Leaf Stalk Smooth Closed Pf: stalk not is Field
-- statement:
--   The Leaf Stalk Smooth Closed Pf construction uses the stalk not is Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafStalkSmoothClosedPf.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafStalkSmoothClosedPf.lean#L16-L26

import Definitions.hex_5e.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_LeafSmoothOfNormalPf
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_83.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_LeafStalkSmoothClosedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 Order
open LateralTheory LateralTheory.E LateralTheory.E.LeafStalkSmoothClosedPf

theorem LateralTheory.E.LeafStalkSmoothClosedPf.stalk_not_isField {X : Scheme.{0}} [IsIntegral X] (y : X) (hy : y ≠ genericPoint X) :
    ¬ IsField (X.presheaf.stalk y) := by sorry

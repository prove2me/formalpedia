-- Prove2me | Theorems.hex_41.hex_68.Thm_LateralTheory_E_LeafTw0TwFreePf_aug_mk
-- name    : LateralTheory.E.LeafTw0TwFreePf.aug_mk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:37:42.67774+00:00
-- url     : https://prove2.me/theorems/4168c0c3-abcb-5e74-b631-a4c302f04f66
-- title:
--   Leaf Tw0 Tw Free Pf: aug mk
-- statement:
--   The Leaf Tw0 Tw Free Pf construction uses the aug mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0TwFreeOf.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0TwFreeOf.lean#L15-L18

import Definitions.hex_06.hex_c7.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0GenFreeOf
import Definitions.hex_46.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0TwFreeOf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0TwFreePf

theorem LateralTheory.E.LeafTw0TwFreePf.aug_mk (q : ℕ) (A : CommRingCat.{0}) (ζ : Prim q A) :
    aug q A (Submodule.Quotient.mk (Finsupp.single ζ 1)) = 1 := by sorry

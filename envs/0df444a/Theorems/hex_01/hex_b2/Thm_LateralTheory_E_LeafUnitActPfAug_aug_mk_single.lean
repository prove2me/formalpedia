-- Prove2me | Theorems.hex_01.hex_b2.Thm_LateralTheory_E_LeafUnitActPfAug_aug_mk_single
-- name    : LateralTheory.E.LeafUnitActPfAug.aug_mk_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:59.089235+00:00
-- url     : https://prove2.me/theorems/01b2d197-a115-4b1c-a7df-962c4b1493ed
-- title:
--   Leaf Unit Act Pf Aug: aug mk single
-- statement:
--   The Leaf Unit Act Pf Aug construction uses the aug mk single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitActPfAug.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitActPfAug.lean#L21-L23

import Definitions.hex_1c.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPf
import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitActPfAug

theorem LateralTheory.E.LeafUnitActPfAug.aug_mk_single (q : ℕ) {A : Type} [CommRing A] (ζ : Prim q A) :
    aug q A (Submodule.Quotient.mk (Finsupp.single ζ 1)) = 1 := by sorry

-- Prove2me | Theorems.hex_2f.hex_96.Thm_LateralTheory_E_LeafHalf1Pf_pb_ext
-- name    : LateralTheory.E.LeafHalf1Pf.pb_ext
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:09.975236+00:00
-- url     : https://prove2.me/theorems/2f96c420-8ac2-5a00-9a88-3dc4513b6ad8
-- title:
--   Leaf Half1 Pf: pb ext
-- statement:
--   The Leaf Half1 Pf construction uses the pb ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L15-L18

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf

theorem LateralTheory.E.LeafHalf1Pf.pb_ext {A B C : Spc} {f : A ⟶ C} {g : B ⟶ C} {n : ℕ} {X : Scheme.{0}} {z w : Sx (pullback f g) n X}
    (h1 : ((pullback.fst f g).app _).app _ z = ((pullback.fst f g).app _).app _ w)
    (h2 : ((pullback.snd f g).app _).app _ z = ((pullback.snd f g).app _).app _ w) : z = w := by sorry

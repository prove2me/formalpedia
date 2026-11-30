-- Prove2me | Theorems.hex_3d.hex_57.Thm_LateralTheory_E_LeafHalf1Pf_pb_exists
-- name    : LateralTheory.E.LeafHalf1Pf.pb_exists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:04.939775+00:00
-- url     : https://prove2.me/theorems/3d570f58-56b8-59bb-967c-c9a4ba57c9a6
-- title:
--   Leaf Half1 Pf: pb exists
-- statement:
--   The Leaf Half1 Pf construction uses the pb exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L20-L23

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

theorem LateralTheory.E.LeafHalf1Pf.pb_exists {A B C : Spc} (f : A ⟶ C) (g : B ⟶ C) {n : ℕ} {X : Scheme.{0}} (a : Sx A n X) (b : Sx B n X)
    (h : (f.app _).app _ a = (g.app _).app _ b) :
    ∃ z : Sx (pullback f g) n X, ((pullback.fst f g).app _).app _ z = a ∧ ((pullback.snd f g).app _).app _ z = b := by sorry

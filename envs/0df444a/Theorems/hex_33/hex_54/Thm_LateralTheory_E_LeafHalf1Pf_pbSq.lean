-- Prove2me | Theorems.hex_33.hex_54.Thm_LateralTheory_E_LeafHalf1Pf_pbSq
-- name    : LateralTheory.E.LeafHalf1Pf.pbSq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:56:07.735964+00:00
-- url     : https://prove2.me/theorems/33544874-a26a-59ac-923e-61f0cfd76677
-- title:
--   Leaf Half1 Pf: pb Sq
-- statement:
--   The Leaf Half1 Pf construction uses the pb Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L8-L13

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

theorem LateralTheory.E.LeafHalf1Pf.pbSq {A B C : Spc} (f : A ⟶ C) (g : B ⟶ C) (n : ℕ) (X : Scheme.{0}) :
    IsPullback (((pullback.fst f g).app (op (SimplexCategory.mk n))).app (op X))
      (((pullback.snd f g).app (op (SimplexCategory.mk n))).app (op X))
      ((f.app (op (SimplexCategory.mk n))).app (op X)) ((g.app (op (SimplexCategory.mk n))).app (op X)) := by sorry

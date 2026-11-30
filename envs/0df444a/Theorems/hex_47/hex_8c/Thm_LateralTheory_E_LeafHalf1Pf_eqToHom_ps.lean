-- Prove2me | Theorems.hex_47.hex_8c.Thm_LateralTheory_E_LeafHalf1Pf_eqToHom_ps
-- name    : LateralTheory.E.LeafHalf1Pf.eqToHom_ps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:56:06.386223+00:00
-- url     : https://prove2.me/theorems/478ca4ca-baf9-4069-abde-8b01cbd853fb
-- title:
--   Leaf Half1 Pf: eq To Hom ps
-- statement:
--   The Leaf Half1 Pf construction uses the eq To Hom ps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L198-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L198-L200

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

theorem LateralTheory.E.LeafHalf1Pf.eqToHom_ps {M N : Type} [Monoid M] [Monoid N] {x y : SingleObj M × SingleObj N} (h : x = y) :
    eqToHom h = (show x ⟶ y from ((1 : M), (1 : N))) := by sorry

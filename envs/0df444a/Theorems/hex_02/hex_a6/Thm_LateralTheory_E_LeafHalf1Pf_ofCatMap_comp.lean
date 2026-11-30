-- Prove2me | Theorems.hex_02.hex_a6.Thm_LateralTheory_E_LeafHalf1Pf_ofCatMap_comp
-- name    : LateralTheory.E.LeafHalf1Pf.ofCatMap_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:56:06.870006+00:00
-- url     : https://prove2.me/theorems/02a65daf-c827-53c8-9d6b-35c7d3958ef8
-- title:
--   Leaf Half1 Pf: of Cat Map comp
-- statement:
--   The Leaf Half1 Pf construction uses the of Cat Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L153-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L153-L158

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

theorem LateralTheory.E.LeafHalf1Pf.ofCatMap_comp {C D F : CommRingCat.{0} ⥤ Cat.{0,0}} (α : C ⟶ D) (β : D ⟶ F) :
    ofCatMap (α ≫ β) = ofCatMap α ≫ ofCatMap β := by sorry

-- Prove2me | Theorems.hex_02.hex_5d.Thm_LateralTheory_CohomologicalPurity_Thom_RepPt_symm_comp
-- name    : LateralTheory.CohomologicalPurity.Thom.RepPt.symm_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:55:38.396926+00:00
-- url     : https://prove2.me/theorems/025d67ae-8d4b-41d1-b861-0d482fe2cd9a
-- title:
--   Rep Pt: symm comp
-- statement:
--   The Rep Pt construction uses the symm comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRepPtPf.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRepPtPf.lean#L25-L27

import Definitions.hex_db.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRep0OfVec
import Definitions.hex_88.hex_76.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRepPtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.RepPt

theorem LateralTheory.CohomologicalPurity.Thom.RepPt.symm_comp {V U : Scheme.{0}} (B : Type) [CommRing B] (f : V ⟶ U) (g : U ⟶ Spec (CommRingCat.of B)) :
    (specEq V B).symm (f ≫ g) = (specEq U B).symm g ≫ f.appTop := by sorry

-- Prove2me | Theorems.hex_06.hex_3d.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_dbl_hom_ext
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.dbl_hom_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:36:40.220079+00:00
-- url     : https://prove2.me/theorems/063d03fc-a32f-526f-b008-9c115f19789a
-- title:
--   Exc P: dbl hom ext
-- statement:
--   The Exc P construction uses the dbl hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcPPf.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcPPf.lean#L21-L22

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_7b.hex_a3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.dbl_hom_ext {P : Arrow Spc} {X : Spc} {f g : dbl P ⟶ X} (h0 : dbl.inl P ≫ f = dbl.inl P ≫ g)
    (h1 : dbl.inr P ≫ f = dbl.inr P ≫ g) : f = g := by sorry

-- Prove2me | Theorems.hex_03.hex_6f.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_toHom_pull
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.toHom_pull
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:53:55.171311+00:00
-- url     : https://prove2.me/theorems/036fb69c-ec0a-53af-8221-1f5b0f9f8540
-- title:
--   Exc Sp: to Hom pull
-- statement:
--   The Exc Sp construction uses the to Hom pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsRelPfSplit.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsRelPfSplit.lean#L8-L17

import Definitions.hex_98.hex_1a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPf
import Definitions.hex_1c.hex_9f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex Pretriangulated
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.toHom_pull (R : Type) [CommRing R] {K L : Cx R} (f : K ⟶ L) (F : Shv R) (n : ℤ) (x : HK R L F n) :
    CohomologyClass.toHom (HK.pull R f F n x) =
      (HomotopyCategory.quotient _ _).map f ≫ CohomologyClass.toHom x := by sorry

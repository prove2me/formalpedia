-- Prove2me | Theorems.hex_38.hex_94.Thm_GlobalTheory_CMModel_stable_single
-- name    : GlobalTheory.CMModel.stable_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:18:50.511767+00:00
-- url     : https://prove2.me/theorems/38942256-29cd-5885-b688-902683898d75
-- title:
--   CMModel: stable single
-- statement:
--   The CMModel construction uses the stable single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DatumOfIsIntegersLattice.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DatumOfIsIntegersLattice.lean#L54-L57

import Mathlib
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped IntermediateField
open GlobalTheory GlobalTheory.CMModel

theorem GlobalTheory.CMModel.stable_single (L : PeriodPair) (t : ℂ) :
    Stable L ℚ⟮L.weierstrassP t, L.derivWeierstrassP t⟯ (fun _ : Unit => t) := by sorry

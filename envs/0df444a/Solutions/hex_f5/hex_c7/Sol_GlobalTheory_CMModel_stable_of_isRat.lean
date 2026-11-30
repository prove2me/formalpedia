-- Prove2me | solution 1 for GlobalTheory.CMModel.stable_of_isRat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:59:19.882996+00:00
-- url     : https://prove2.me/submissions/5574430b-ad00-4076-94bd-bbb8b7fe6485

import Mathlib
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Theorems.hex_13.hex_da.Thm_GlobalTheory_ConjPoint_IsRat_isConj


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
namespace GlobalTheory.CMModel
theorem _root_.solution {L : PeriodPair} {F : IntermediateField ℚ ℂ} {ι : Type} {T : ι → ℂ}
    (h : ∀ i, GlobalTheory.ConjPoint.IsRat L F (T i)) : Stable L F T :=
  fun _ hσ => ⟨Equiv.refl _, fun i => (h i).isConj hσ⟩
end GlobalTheory.CMModel

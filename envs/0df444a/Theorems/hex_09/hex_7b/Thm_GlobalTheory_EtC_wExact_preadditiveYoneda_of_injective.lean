-- Prove2me | Theorems.hex_09.hex_7b.Thm_GlobalTheory_EtC_wExact_preadditiveYoneda_of_injective
-- name    : GlobalTheory.EtC.wExact_preadditiveYoneda_of_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:37:46.757588+00:00
-- url     : https://prove2.me/theorems/097b463f-147b-595c-978b-01680d2f53cb
-- title:
--   Et C: w Exact preadditive Yoneda of injective
-- statement:
--   The Et C construction uses the w Exact preadditive Yoneda of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WExactPreadditiveYonedaOfInjective.lean#L11-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WExactPreadditiveYonedaOfInjective.lean#L11-L52

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentedExactIffStatement
import Definitions.hex_84.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlternatingCofaceMapComplexPreadditiveYonedaDApp
import Definitions.hex_db.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WExactPreadditiveYonedaOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.wExact_preadditiveYoneda_of_injective (R : Type) [CommRing R] (T : Type 1) [Category.{0} T]
    (Ψ : T ⥤ PShᵒᵖ) (U : T) (X : CosimplicialObject T) (a : (CosimplicialObject.const T).obj U ⟶ X)
    (J : Shv R) (hJ : Injective J) (hq : QuasiIso ((chains R).map (lev Ψ a))) :
    WExact (Ψ ⋙ (free R).op ⋙ preadditiveYoneda.obj J) a := by sorry

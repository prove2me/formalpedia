-- Prove2me | Theorems.hex_24.hex_e3.Thm_GlobalTheory_EtC_FinitaryOfLocBij_isPushout_pushouts
-- name    : GlobalTheory.EtC.FinitaryOfLocBij.isPushout_pushouts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:39:49.779105+00:00
-- url     : https://prove2.me/theorems/24e3659f-44dd-5f5d-bc27-a4fc24b63178
-- title:
--   Finitary Of Loc Bij: is Pushout pushouts
-- statement:
--   The Finitary Of Loc Bij construction uses the is Pushout pushouts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitaryOfLocallyBijectiveFromFilteredFunctor.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitaryOfLocallyBijectiveFromFilteredFunctor.lean#L42-L51

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_21.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCoverModelOfIsColimit
import Definitions.hex_32.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreservesFilteredColimitsModuleCatIffForgetIffEl
import Definitions.hex_7f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsColimitPushoutUnder
import Definitions.hex_20.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsSepGlueOfSurjectiveFamily
import Definitions.hex_ce.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafSectionEqZeroAtStageOfFilteredColimitStatement
import Definitions.hex_b7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitaryOfLocallyBijectiveFromFilteredFunctor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FinitaryOfLocBij
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.FinitaryOfLocBij.isPushout_pushouts {C : Type*} [Category C] {A C₁ C₂ X B₁ B₂ P Q : C} {u₁ : A ⟶ C₁}
    {u₂ : A ⟶ C₂} {f : A ⟶ X} {i₁ : C₁ ⟶ B₁} {g₁ : X ⟶ B₁} {i₂ : C₂ ⟶ B₂} {g₂ : X ⟶ B₂}
    {p₁ : C₁ ⟶ P} {p₂ : C₂ ⟶ P} {q₁ : B₁ ⟶ Q} {q₂ : B₂ ⟶ Q} {w : P ⟶ Q}
    (h₁ : IsPushout u₁ f i₁ g₁) (h₂ : IsPushout u₂ f i₂ g₂) (hP : IsPushout u₁ u₂ p₁ p₂)
    (hQ : IsPushout g₁ g₂ q₁ q₂) (e₁ : p₁ ≫ w = i₁ ≫ q₁) (e₂ : p₂ ≫ w = i₂ ≫ q₂) :
    IsPushout (u₁ ≫ p₁) f w (g₁ ≫ q₁) := by sorry

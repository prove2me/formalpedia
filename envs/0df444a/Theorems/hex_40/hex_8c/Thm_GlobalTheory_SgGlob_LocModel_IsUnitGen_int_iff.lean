-- Prove2me | Theorems.hex_40.hex_8c.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_int_iff
-- name    : GlobalTheory.SgGlob.LocModel.IsUnitGen.int_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:37:38.077233+00:00
-- url     : https://prove2.me/theorems/408c6fd4-a303-541a-9323-f263b1ffb1a0
-- title:
--   Is Unit Gen: int iff
-- statement:
--   The Is Unit Gen construction uses the int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsHaarSplit.lean#L81-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsHaarSplit.lean#L81-L93

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
open GlobalTheory GlobalTheory.SgGlob GlobalTheory.SgGlob.LocModel
variable {K B : Type} [Field K] [ValuativeRel K] [CommRing B] [Algebra K B]
open GlobalTheory.SgGlob.LocModel.IsUnitGen
variable {cj : B ≃ₐ[K] B} {θ : B} {t n : K} (h : IsUnitGen cj θ t n)
include h

theorem GlobalTheory.SgGlob.LocModel.IsUnitGen.int_iff (a b : K) : IsIntegral 𝒪[K] (algebraMap K B a + algebraMap K B b * θ) ↔ a ∈ 𝒪[K] ∧ b ∈ 𝒪[K] := by sorry

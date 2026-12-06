-- Prove2me | Theorems.hex_24.hex_be.Thm_UpperTheory_archimedeanUnitary_le_iSup_embU_and_commute
-- name    : UpperTheory.archimedeanUnitary_le_iSup_embU_and_commute
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:44:28.259513+00:00
-- url     : https://prove2.me/theorems/24be1d39-5b6b-5d94-b3ea-002f9477f762
-- title:
--   Upper Theory: archimedean Unitary le i Sup emb U and commute
-- statement:
--   The Upper Theory construction uses the archimedean Unitary le i Sup emb U and commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ArchimedeanUnitaryLeISupEmbUAndCommute.lean#L45-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ArchimedeanUnitaryLeISupEmbUAndCommute.lean#L45-L59

import Mathlib
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryArchimedean
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_21.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ArchimedeanUnitaryLeISupEmbUAndCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.BasicNotions
open scoped TensorProduct
open GlobalTheory.DefU Matrix

theorem UpperTheory.archimedeanUnitary_le_iSup_embU_and_commute :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), infU E n ≤ (⨆ τ : E →+* ℂ, embU n τ) ∧ ∀ τ τ' : E →+* ℂ, InfinitePlace.mk τ ≠ InfinitePlace.mk τ' → ∀ a ∈ embU (E := E) n τ, ∀ b ∈ embU n τ', a * b = b * a := by sorry

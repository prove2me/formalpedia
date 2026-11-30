-- Prove2me | Theorems.hex_38.hex_fa.Thm_GlobalTheory_CuspRep_InfType_expo_of_infType
-- name    : GlobalTheory.CuspRep.InfType.expo_of_infType
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:07:06.522056+00:00
-- url     : https://prove2.me/theorems/38faeb23-bd1e-5b5d-a379-aa224cbdf4a0
-- title:
--   Inf Type: expo of inf Type
-- statement:
--   The Inf Type construction uses the expo of inf Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharExponentOfInfinityType.lean#L123-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharExponentOfInfinityType.lean#L123-L158

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.InfType
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.CuspRep.InfType.expo_of_infType : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (χ : HChar E), (∀ n : (E →+* ℂ) → ℤ, χ.IsAlg n → ∀ τ, expo χ τ = n τ) ∧ (∀ s : ℝ, χ.IsAbsPow s → ∀ τ, expo χ τ = s) ∧ ∀ (I : Type) [Fintype I] (φ : I → E →+* ℂ) (n : I → ℤ), Function.Injective (fun i => InfinitePlace.mk (φ i)) → χ.HasInf φ n → ∀ i, expo χ (φ i) = (n i : ℂ) / 2 ∧ expo χ (ComplexEmbedding.conjugate (φ i)) = -(n i : ℂ) / 2 := by sorry

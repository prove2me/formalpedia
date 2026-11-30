-- Prove2me | Theorems.hex_18.hex_65.Thm_GlobalTheory_CompanionTheory_LocDual_ExactAnn_ann_of_pairing
-- name    : GlobalTheory.CompanionTheory.LocDual.ExactAnn.ann_of_pairing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:03:22.53963+00:00
-- url     : https://prove2.me/theorems/186585ac-fbb3-5d2d-920b-746c84e397b9
-- title:
--   Exact Ann: ann of pairing
-- statement:
--   The Exact Ann construction uses the ann of pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/MemOfMkMemRange.lean#L82-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/MemOfMkMemRange.lean#L82-L162

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_a9.hex_58.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_MemOfMkMemRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.ExactAnn
variable {k : Type*} [Field k]
variable {E : Type*} [AddCommGroup E] [Module k E]
variable {E' : Type*} [AddCommGroup E'] [Module k E']

theorem GlobalTheory.CompanionTheory.LocDual.ExactAnn.ann_of_pairing (Z B S : Submodule k E) (Z' B' S' : Submodule k E')
    (Φ : ↥Z →ₗ[k] ↥Z' →ₗ[k] k)
    (hBl : ∀ a : ↥Z, (a : E) ∈ B → ∀ b, Φ a b = 0) (hBr : ∀ b : ↥Z', (b : E') ∈ B' → ∀ a, Φ a b = 0)
    (hL : ∀ a : ↥Z, (∀ b, Φ a b = 0) → (a : E) ∈ B) (hR : ∀ b : ↥Z', (∀ a, Φ a b = 0) → (b : E') ∈ B')
    [FiniteDimensional k (↥Z ⧸ B.comap Z.subtype)] [FiniteDimensional k (↥Z' ⧸ B'.comap Z'.subtype)]
    (hBS : B ≤ S) (hSZ : S ≤ Z) (hBS' : B' ≤ S') (hSZ' : S' ≤ Z')
    (horth : ∀ (a : ↥Z) (b : ↥Z'), (a : E) ∈ S → (b : E') ∈ S' → Φ a b = 0)
    (hdim : finrank k (↥Z ⧸ B.comap Z.subtype) ≤ finrank k (↥S ⧸ B.comap S.subtype) +
      finrank k (↥S' ⧸ B'.comap S'.subtype)) :
    (∀ a : ↥Z, (∀ b : ↥Z', (b : E') ∈ S' → Φ a b = 0) → (a : E) ∈ S) ∧
    (∀ b : ↥Z', (∀ a : ↥Z, (a : E) ∈ S → Φ a b = 0) → (b : E') ∈ S') := by sorry

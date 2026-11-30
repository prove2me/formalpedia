-- Prove2me | Theorems.hex_42.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Basis_exists_ideal_cover
-- name    : GlobalTheory.CompanionTheory.Ar.Basis.exists_ideal_cover
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:30:59.365377+00:00
-- url     : https://prove2.me/theorems/429e2a1f-a543-5b87-9c51-6d00f3487ebd
-- title:
--   Basis: exists ideal cover
-- statement:
--   The Basis construction uses the exists ideal cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalExtensionProjectiveModule.lean#L28-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalExtensionProjectiveModule.lean#L28-L91

import Mathlib
import Definitions.hex_b4.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtension
import Definitions.hex_d3.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalExtensionProjectiveModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Basis

theorem GlobalTheory.CompanionTheory.Ar.Basis.exists_ideal_cover {R : Type} [CommRing R] [IsDedekindDomain R] (g : ℕ) :
    ∀ (B : Type) [AddCommGroup B] [Module R B] [Module.Finite R B] [Module.IsTorsionFree R B],
      Module.finrank R B = g →
      ∃ (ι : Type) (_ : Fintype ι) (I : ι → Ideal R) (b : ∀ i, I i →ₗ[R] B),
        Fintype.card ι = g ∧ (∀ i, I i ≠ ⊥) ∧ ⨆ i, LinearMap.range (b i) = ⊤ := by sorry

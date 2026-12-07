-- Prove2me | Theorems.hex_3f.hex_42.Thm_GlobalTheory_T_lagrangian_invariant_functional_exists
-- name    : GlobalTheory.T.lagrangian_invariant_functional_exists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:32.739475+00:00
-- url     : https://prove2.me/theorems/3f4291a9-badd-57a5-bfe3-03822edcfdb0
-- title:
--   T: lagrangian invariant functional exists
-- statement:
--   The T construction uses the lagrangian invariant functional exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RationalUnitsHaarCharacterOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RationalUnitsHaarCharacterOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_96.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RationalUnitsHaarCharacterOne
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_65.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RationalUnitsHaarCharacterOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lagrangian_invariant_functional_exists : ∀ (F : Type) [Field F] [NumberField F] [LocallyCompactSpace (AdeleRing (𝓞 F) F)] [Invertible (2 : AdeleRing (𝓞 F) F)] (κ : Type) [Fintype κ] (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ), Continuous ψ → ψ ≠ 1 → (∀ a : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) a) = 1) → ∀ L : Submodule F ((κ → F) × (κ → F)), (∀ w, w ∈ L ↔ ∀ w' ∈ L, w.1 ⬝ᵥ w'.2 = w'.1 ⬝ᵥ w.2) → ∃ l ∈ (adeleClass F).adm κ, (∃ Φ ∈ schA F κ, l Φ ≠ 0) ∧ (∀ y ∈ Submodule.span (AdeleRing (𝓞 F) F) ((fun w : (κ → F) × (κ → F) => ((fun i => algebraMap F (AdeleRing (𝓞 F) F) (w.1 i), fun i => algebraMap F (AdeleRing (𝓞 F) F) (w.2 i)) : (κ → AdeleRing (𝓞 F) F) × (κ → AdeleRing (𝓞 F) F))) '' L), ∀ Φ ∈ schA F κ, l (schr ψ y Φ) = l Φ) ∧ ∀ (s : ((κ → F) × (κ → F)) ≃ₗ[F] ((κ → F) × (κ → F))) (sA : ((κ → AdeleRing (𝓞 F) F) × (κ → AdeleRing (𝓞 F) F)) →ₗ[AdeleRing (𝓞 F) F] ((κ → AdeleRing (𝓞 F) F) × (κ → AdeleRing (𝓞 F) F))) (T : Module.End ℂ ((κ → AdeleRing (𝓞 F) F) → ℂ)) (a : ℂ), (∀ w, sA (fun i => algebraMap F (AdeleRing (𝓞 F) F) (w.1 i), fun i => algebraMap F (AdeleRing (𝓞 F) F) (w.2 i)) = (fun i => algebraMap F (AdeleRing (𝓞 F) F) ((s w).1 i), fun i => algebraMap F (AdeleRing (𝓞 F) F) ((s w).2 i))) → (∀ w, s w ∈ L ↔ w ∈ L) → (∀ Φ ∈ schA F κ, T Φ ∈ schA F κ) → (∀ w, ∀ Φ ∈ schA F κ, T (schr ψ w Φ) = schr ψ (sA w) (T Φ)) → (∀ Φ ∈ schA F κ, thetaSum F (T Φ) = a * thetaSum F Φ) → ∀ Φ ∈ schA F κ, l (T Φ) = a * l Φ := by sorry

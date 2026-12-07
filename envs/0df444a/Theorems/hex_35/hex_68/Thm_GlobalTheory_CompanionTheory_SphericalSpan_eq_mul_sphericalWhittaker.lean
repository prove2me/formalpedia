-- Prove2me | Theorems.hex_35.hex_68.Thm_GlobalTheory_CompanionTheory_SphericalSpan_eq_mul_sphericalWhittaker
-- name    : GlobalTheory.CompanionTheory.SphericalSpan.eq_mul_sphericalWhittaker
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:50:12.25748+00:00
-- url     : https://prove2.me/theorems/35685d59-c9e4-5f5c-9c16-08894e6c21ea
-- title:
--   Spherical Span: eq mul spherical Whittaker
-- statement:
--   The Spherical Span construction uses the eq mul spherical Whittaker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedWhittakerSphericalSpan.lean#L106-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedWhittakerSphericalSpan.lean#L106-L118

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_09.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedWhittakerSphericalSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory.CompanionTheory.SphericalSpan

theorem GlobalTheory.CompanionTheory.SphericalSpan.eq_mul_sphericalWhittaker :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (n : ℕ) (ψ₀ : AddChar F ℂ), (∀ x ∈ 𝒪[F], ψ₀ x = 1) →
      (∃ x : F, (GLnLocal.uniformizer F : F) * x ∈ 𝒪[F] ∧ ψ₀ x ≠ 1) →
      ∀ (z : Fin n → ℂˣ) (W : GL (Fin n) F → ℂ),
        W ∈ Submodule.span ℂ {f : GL (Fin n) F → ℂ | ∃ h : GL (Fin n) F,
          f = fun g => Spherical.sphericalWhittaker ψ₀ z (g * h)} →
        (∀ g, ∀ k ∈ GLnLocal.integralGL F n, W (g * k) = W g) →
        ∀ g, W g = W 1 * Spherical.sphericalWhittaker ψ₀ z g := by sorry

-- Prove2me | Theorems.hex_3e.hex_4a.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_scat_on_span
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.scat_on_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:03:35.17166+00:00
-- url     : https://prove2.me/theorems/3e4a095d-a0d5-53e0-b159-74fdc815342f
-- title:
--   Invariant Submodule Monic Polynomial: scat on span
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the scat on span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/ScatOnSpan.lean#L177-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/ScatOnSpan.lean#L177-L217

import Definitions.hex_6c.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_TruncatedCuspIrreducibility_IsOrthogonalProjectionTwoLines
import Definitions.hex_e4.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ScatOnSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic PositivityTheory.Rg.Tf.IntegralApplyAeEq PositivityTheory.Rg.Tf.Adel ContinuousLinearMap
open scoped InnerProductSpace
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.scat_on_span (hM : Main) (J : L V →ₗᵢ[ℂ] H) (J' : L W →ₗᵢ[ℂ] H) (P : H →L[ℂ] H) (hP : IsOrthogonalProjectionTwoLines J J' P)
    (shift : ∀ (t : ℝ) (u u' : L V) (v v' : L W), (∀ᵐ x : ℝ, u' x = u (x + t)) → (∀ᵐ x : ℝ, v' x = v (x + t)) →
      ⟪J u', J' v⟫_ℂ = ⟪J u, J' v'⟫_ℂ)
    (causal : ∀ (s : ℝ) (u : L V) (v : L W), (∀ᵐ x : ℝ, x ≤ s → u x = 0) → (∀ᵐ x : ℝ, x ≤ 2 * 0 - s → v x = 0) →
      ⟪J u, J' v⟫_ℂ = 0)
    (B : H →L[ℂ] H) (β : ℝ → V →L[ℂ] V) (β' : ℝ → W →L[ℂ] W) (hβ : Ker β) (hβ' : Ker β') (hu : IsUnit (symb β 0))
    (hu' : IsUnit (symb β' 0)) (hB : IsSelfAdjoint B) (hBJ : Conv J J B β) (hBJ' : Conv J' J' B β')
    (hc : ∀ (T : ℝ) (Λ : H →L[ℂ] H), 0 ≤ T → IsTrunc J J' T Λ → IsCompactOperator (Λ ∘L B ∘L P)) :
    ∃ N : W ≃ₗᵢ[ℂ] V,
      (∀ (Y : H →L[ℂ] H) (β : ℝ → V →L[ℂ] V) (β' : ℝ → W →L[ℂ] W), Ker β → Ker β' → Conv J J Y β → Conv J' J' Y β' →
        ∀ w, N (symb β' 0 w) = symb β 0 (N w)) ∧
      ∀ (X Λ : H →L[ℂ] H) (κ : ℝ → V →L[ℂ] W) (T C : ℝ), Ker κ → Conv J J' X κ → X ∘L P = P ∘L X → 0 ≤ T →
        IsTrunc J J' T Λ → IsTraceClass (Λ ∘L X ∘L P ∘L Λ) →
        (∀ z : ℂ, |z.re| ≤ 1 → ‖symb κ z‖ ≤ C / (1 + |z.im|)) →
        ‖trace (Λ ∘L X ∘L P ∘L Λ) -
            (1 / 2 : ℂ) * LinearMap.trace ℂ V ((N.toLinearEquiv : W →ₗ[ℂ] V) ∘ₗ (symb κ 0 : V →ₗ[ℂ] W))‖ ≤
          Module.finrank ℂ V * C * Real.exp (-2 * T) := by sorry

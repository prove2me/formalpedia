-- Prove2me | Theorems.hex_09.hex_0a.Thm_GlobalTheory_T_derivatives_coefficients_convolutionFixed_vector
-- name    : GlobalTheory.T.derivatives_coefficients_convolutionFixed_vector
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:21:33.367327+00:00
-- url     : https://prove2.me/theorems/090a97d6-e2a4-5110-be47-df7b40fac799
-- title:
--   T: derivatives coefficients convolution Fixed vector
-- statement:
--   The T construction uses the derivatives coefficients convolution Fixed vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DerivativesCoefficientsConvolutionFixedVectorStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DerivativesCoefficientsConvolutionFixedVectorStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivativesCoefficientsConvolutionFixedVector
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_85.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivativesCoefficientsConvolutionFixedVectorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.derivatives_coefficients_convolutionFixed_vector : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (α : Matrix (Fin n) (Fin n) ℂ → ℂ) (s : H), IsURepOn (UJset ε) σ → SmoothOnG ε α → HasCompactSupport (fun g : UJ ε => α (umat g)) → (∀ u : H, ∫ g : UJ ε, α (umat g) * ⟪u, σ (umat g) s⟫_ℂ ∂(muG ε) = ⟪u, s⟫_ℂ) → (∀ u, SmoothOnG ε (fun g => ⟪u, σ g s⟫_ℂ)) ∧ ∀ w : List (Fin n × Fin n), ∃ s' : H, ∀ u, ∀ g ∈ UJset ε, Eword ε w (fun x => ⟪u, σ x s⟫_ℂ) g = ⟪u, σ g s'⟫_ℂ := by sorry

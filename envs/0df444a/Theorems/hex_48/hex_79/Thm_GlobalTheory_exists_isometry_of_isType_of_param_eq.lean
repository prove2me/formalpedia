-- Prove2me | Theorems.hex_48.hex_79.Thm_GlobalTheory_exists_isometry_of_isType_of_param_eq
-- name    : GlobalTheory.exists_isometry_of_isType_of_param_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:34:14.902566+00:00
-- url     : https://prove2.me/theorems/48795e3b-edc5-5f9b-865d-5e6e1fc8a04b
-- title:
--   Global Theory: exists isometry of is Type of param eq
-- statement:
--   The Global Theory construction uses the exists isometry of is Type of param eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIsometryOfIsTypeOfParamEq.lean#L14-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIsometryOfIsTypeOfParamEq.lean#L14-L51

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_32.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntertwinerExpOfIntertwiner
import Definitions.hex_1a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLinearEquivOfIrreducibleCapelli
import Definitions.hex_5a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryOfIntertwinerOfIrreducible
import Definitions.hex_1d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryOfIsTypeOfParamEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
open Formalism.REAL (qdet GlRel IsHW)
open GlobalTheory
open Formalism.FourierDecayAlt.P

theorem GlobalTheory.exists_isometry_of_isType_of_param_eq :
    ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [FiniteDimensional ℂ V₁] (V₂ : Type) [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [FiniteDimensional ℂ V₂] (n r : ℕ) (z : (Fin (2 * r + (n + 1) + 1) → ℂ)) (π₁ : Mx (n + 1) r → (V₁ →L[ℂ] V₁)) (π₂ : Mx (n + 1) r → (V₂ →L[ℂ] V₂)) (u₁ u₂ : ℕ → ℝ), inWb (n + 1) r z → 0 < Tz (n + 1) r z → IsType (n + 1) r z π₁ u₁ → IsType (n + 1) r z π₂ u₂ → (∀ i ∈ Finset.Icc 1 (n + 1), u₁ i = u₂ i) → ∃ φ : V₁ ≃ₗᵢ[ℂ] V₂, ∀ h ∈ UWset (n + 1) r z, ∀ v, φ (π₁ h v) = π₂ h (φ v) := by sorry

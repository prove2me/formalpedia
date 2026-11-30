-- Prove2me | Theorems.hex_3e.hex_00.Thm_GlobalTheory_intertwiner_dOp_of_stabiliser
-- name    : GlobalTheory.intertwiner_dOp_of_stabiliser
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:34:49.998728+00:00
-- url     : https://prove2.me/theorems/3e0097b2-4cb6-5d32-80e8-ebf4c38ac3fe
-- title:
--   Global Theory: intertwiner d Op of stabiliser
-- statement:
--   The Global Theory construction uses the intertwiner d Op of stabiliser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntertwinerDOpOfStabiliser.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntertwinerDOpOfStabiliser.lean#L10-L31

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_38.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntertwinerDOpOfStabiliser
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
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QrD
open GlobalTheory

theorem GlobalTheory.intertwiner_dOp_of_stabiliser {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
    [FiniteDimensional ℂ V₁] {V₂ : Type} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
    [FiniteDimensional ℂ V₂] {k r : ℕ} {z e : Fin (2 * r + k + 1) → ℂ}
    {π₁ : Mx k r → (V₁ →L[ℂ] V₁)} {π₂ : Mx k r → (V₂ →L[ℂ] V₂)} (T : V₁ →L[ℂ] V₂)
    (h₁ : IsRepW k r z π₁) (h₂ : IsRepW k r z π₂)
    (hT : ∀ h ∈ UWset k r z, h *ᵥ e = e → ∀ v, T (π₁ h v) = π₂ h (T v))
    {X : Mx k r} (hX : InLieW k r z X) (he : X *ᵥ e = 0) (v : V₁) :
    T (dOp π₁ X v) = dOp π₂ X (T v) := by sorry

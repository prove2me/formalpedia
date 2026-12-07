-- Prove2me | Theorems.hex_27.hex_b8.Thm_GlobalTheory_CompanionTheory_RankinSelberg_whittaker_right_unipotent_translate
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.whittaker_right_unipotent_translate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:28.521306+00:00
-- url     : https://prove2.me/theorems/27b85f43-f19c-55dd-9027-4a54306f1270
-- title:
--   Rankin Selberg: whittaker right unipotent translate
-- statement:
--   The Rankin Selberg construction uses the whittaker right unipotent translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFunctionalEquation.lean#L44-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFunctionalEquation.lean#L44-L53

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_02.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFunctionalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open scoped ValuativeRel ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinSelberg.whittaker_right_unipotent_translate {ψ : AddChar F Circle} {μ₁ μ₂ : Fˣ →* ℂˣ} {φ : (Fin 2 → F) → ℂ} {x : F} (hA : ∀ g, W2 ψ μ₁ μ₂ φ (g * uni2 x) =
      ((μ₂ (GeneralLinearGroup.det (uni2 x)) : ℂˣ) : ℂ) * mp (GeneralLinearGroup.det (uni2 x)) (1 / 2) *
        W2 ψ μ₁ μ₂ (fun r => φ (r ᵥ* ((uni2 x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))) g) :
    (fun g => W2 ψ μ₁ μ₂ φ (g * uni2 x)) =
      W2 ψ μ₁ μ₂ (fun r => φ (r ᵥ* ((uni2 x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))) := by sorry

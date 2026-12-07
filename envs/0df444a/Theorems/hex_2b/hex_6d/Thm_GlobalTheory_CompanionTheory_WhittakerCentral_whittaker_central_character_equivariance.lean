-- Prove2me | Theorems.hex_2b.hex_6d.Thm_GlobalTheory_CompanionTheory_WhittakerCentral_whittaker_central_character_equivariance
-- name    : GlobalTheory.CompanionTheory.WhittakerCentral.whittaker_central_character_equivariance
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:24.065523+00:00
-- url     : https://prove2.me/theorems/2b6d8ebb-a79f-5770-a8c4-791284137bab
-- title:
--   Whittaker Central: whittaker central character equivariance
-- statement:
--   The Whittaker Central construction uses the whittaker central character equivariance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCentralCharacter.lean#L46-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCentralCharacter.lean#L46-L98

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_6a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCentralCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerCentral
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WhittakerCentral.whittaker_central_character_equivariance (ψ : AddChar F Circle) (μ₁ μ₂ : Fˣ →* ℂˣ) (φ : (Fin 2 → F) → ℂ) (a : Fˣ)
    (g : GL (Fin 2) F) :
    W2 ψ μ₁ μ₂ φ (dg2 a a * g) = ((μ₁ a * μ₂ a : ℂˣ) : ℂ) * W2 ψ μ₁ μ₂ φ g := by sorry

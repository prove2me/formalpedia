-- Prove2me | Theorems.hex_41.hex_fa.Thm_GlobalTheory_CompanionTheory_RSLocal_integrable_phi
-- name    : GlobalTheory.CompanionTheory.RSLocal.integrable_phi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:22.032954+00:00
-- url     : https://prove2.me/theorems/41fa94fd-47bc-5dbb-ac4b-fe7641d3c295
-- title:
--   RSLocal: integrable phi
-- statement:
--   The RSLocal construction uses the integrable phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalSecond.lean#L140-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalSecond.lean#L140-L163

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal NNReal Convolution
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSLocal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSLocal.integrable_phi (μ : Measure F) [μ.IsAddHaarMeasure] {g₁ g₃ k : F → ℂ} (hk : Measurable k)
    (h₁ : g₁ ∈ schwartzBruhat F) (h₃ : g₃ ∈ schwartzBruhat F)
    (hb : ∀ M : ℤ, Integrable (fun τ => (valBall F M : Set F).indicator (fun _ => (1 : ℂ)) τ * k τ) μ) :
    Integrable (fun p : F × F => g₁ p.1 * g₃ (p.2 - p.1) * k p.2) (μ.prod μ) := by sorry

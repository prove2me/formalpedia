-- Prove2me | Theorems.hex_35.hex_ec.Thm_GlobalTheory_CompanionTheory_RSLocal_conv_fourier
-- name    : GlobalTheory.CompanionTheory.RSLocal.conv_fourier
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:18.326007+00:00
-- url     : https://prove2.me/theorems/35ec67ce-efaf-554e-8aa9-7ef7f5a88990
-- title:
--   RSLocal: conv fourier
-- statement:
--   The RSLocal construction uses the conv fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalSecond.lean#L103-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalSecond.lean#L103-L124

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

theorem GlobalTheory.CompanionTheory.RSLocal.conv_fourier (μ : Measure F) [μ.IsAddHaarMeasure] {ψ : AddChar F Circle} (hψ : Continuous ψ)
    {g₁ g₃ : F → ℂ} (h₁ : g₁ ∈ schwartzBruhat F) (h₃ : g₃ ∈ schwartzBruhat F) (a : F) :
    localFourier μ ψ (conv μ g₁ g₃) a = localFourier μ ψ g₁ a * localFourier μ ψ g₃ a := by sorry

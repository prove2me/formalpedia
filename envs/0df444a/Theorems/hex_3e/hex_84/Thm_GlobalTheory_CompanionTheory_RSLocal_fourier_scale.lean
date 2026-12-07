-- Prove2me | Theorems.hex_3e.hex_84.Thm_GlobalTheory_CompanionTheory_RSLocal_fourier_scale
-- name    : GlobalTheory.CompanionTheory.RSLocal.fourier_scale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:14.903781+00:00
-- url     : https://prove2.me/theorems/3e844d35-78ae-5482-9f73-175dd0b47c59
-- title:
--   RSLocal: fourier scale
-- statement:
--   The RSLocal construction uses the fourier scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalSecond.lean#L227-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalSecond.lean#L227-L240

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

theorem GlobalTheory.CompanionTheory.RSLocal.fourier_scale (μ : Measure F) [μ.IsAddHaarMeasure] (ψ : AddChar F Circle) (b : Fˣ) (f : F → ℂ) (w : F) :
    ∫ y, f y * (ψ (y * w) : ℂ) ∂μ =
      ((modulus (b : F) : ℝ) : ℂ) * localFourier μ ψ (fun x => f (b * x)) (b * w) := by sorry

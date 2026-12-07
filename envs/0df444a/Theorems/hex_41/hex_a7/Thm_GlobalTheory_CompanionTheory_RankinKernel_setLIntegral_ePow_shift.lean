-- Prove2me | Theorems.hex_41.hex_a7.Thm_GlobalTheory_CompanionTheory_RankinKernel_setLIntegral_ePow_shift
-- name    : GlobalTheory.CompanionTheory.RankinKernel.setLIntegral_ePow_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:24.948955+00:00
-- url     : https://prove2.me/theorems/41a7e879-eedc-5a27-b203-0738bb2a15ae
-- title:
--   Rankin Kernel: set LIntegral e Pow shift
-- statement:
--   The Rankin Kernel construction uses the set LIntegral e Pow shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L163-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L163-L189

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinKernel.setLIntegral_ePow_shift (μ : Measure F) [μ.IsAddHaarMeasure] (a : ℝ) (n : ℤ) {u w y₁ : F}
    (hu : u ≠ 0) (hle : modulus w ≤ modulus u) (hy : y₁ ∈ valBall F n) :
    ∫⁻ y in (valBall F n : Set F), ePow a (u * y - w * y₁) ∂μ =
      ePow a u * ∫⁻ y in (valBall F n : Set F), ePow a y ∂μ := by sorry

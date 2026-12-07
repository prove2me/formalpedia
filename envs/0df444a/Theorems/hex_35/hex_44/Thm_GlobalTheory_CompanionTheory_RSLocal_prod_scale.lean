-- Prove2me | Theorems.hex_35.hex_44.Thm_GlobalTheory_CompanionTheory_RSLocal_prod_scale
-- name    : GlobalTheory.CompanionTheory.RSLocal.prod_scale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:26.368387+00:00
-- url     : https://prove2.me/theorems/35440451-6598-560a-b940-91e981d227fe
-- title:
--   RSLocal: prod scale
-- statement:
--   The RSLocal construction uses the prod scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalSecond.lean#L242-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalSecond.lean#L242-L266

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

theorem GlobalTheory.CompanionTheory.RSLocal.prod_scale (μ : Measure F) [μ.IsAddHaarMeasure] (b₁ b₃ : Fˣ) (H : F × F → ℂ) :
    ∫ p, H p ∂(μ.prod μ) = ((modulus (b₁ : F) : ℝ) : ℂ) * ((modulus (b₃ : F) : ℝ) : ℂ) *
      ∫ p : F × F, H ((b₁ : F) * p.1, (b₃ : F) * p.2) ∂(μ.prod μ) := by sorry

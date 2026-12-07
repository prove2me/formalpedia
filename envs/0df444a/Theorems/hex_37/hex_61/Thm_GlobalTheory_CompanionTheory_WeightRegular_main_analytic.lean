-- Prove2me | Theorems.hex_37.hex_61.Thm_GlobalTheory_CompanionTheory_WeightRegular_main_analytic
-- name    : GlobalTheory.CompanionTheory.WeightRegular.main_analytic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:12:56.035484+00:00
-- url     : https://prove2.me/theorems/37616d23-6bb4-5968-ba98-172d3ab0bc15
-- title:
--   Weight Regular: main analytic
-- statement:
--   The Weight Regular construction uses the main analytic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightRegularity.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightRegularity.lean#L71-L74

import Mathlib
import Definitions.hex_f8.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_StepsD
import Definitions.hex_58.hex_2a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_TrDefs
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_93.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightRegularity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeightRegular

theorem GlobalTheory.CompanionTheory.WeightRegular.main_analytic (k : ℕ) (hk : 3 ≤ k) :
    (∀ h : M22, (Matrix.of h).det < 0 → w0 k h = 0) ∧
      ContDiffOn ℝ ⊤ (w0 k) {h : M22 | 0 < (Matrix.of h).det} := by sorry

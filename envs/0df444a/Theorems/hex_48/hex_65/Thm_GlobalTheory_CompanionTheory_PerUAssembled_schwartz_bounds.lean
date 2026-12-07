-- Prove2me | Theorems.hex_48.hex_65.Thm_GlobalTheory_CompanionTheory_PerUAssembled_schwartz_bounds
-- name    : GlobalTheory.CompanionTheory.PerUAssembled.schwartz_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:51.984318+00:00
-- url     : https://prove2.me/theorems/486563bd-86ae-595e-b2c4-c785a18254f9
-- title:
--   Per UAssembled: schwartz bounds
-- statement:
--   The Per UAssembled construction uses the schwartz bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodUnipotentOfParts.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodUnipotentOfParts.lean#L40-L43

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_92.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegenerateTermsVanish
import Definitions.hex_1a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodUnipotentOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUAssembled

theorem GlobalTheory.CompanionTheory.PerUAssembled.schwartz_bounds (f : Sw) (n : ℕ) :
    ∃ C : ℝ, ∀ m ≤ n, ∀ X : M23, (1 + ‖X‖) ^ n * ‖iteratedFDeriv ℝ m f X‖ ≤ C := by sorry

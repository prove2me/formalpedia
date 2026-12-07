-- Prove2me | Theorems.hex_3c.hex_a0.Thm_GlobalTheory_CompanionTheory_Parseval_OneDim_wt_le_near
-- name    : GlobalTheory.CompanionTheory.Parseval.OneDim.wt_le_near
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:13:01.159714+00:00
-- url     : https://prove2.me/theorems/3ca05f21-5d31-58dd-b064-85a6221c6da8
-- title:
--   One Dim: wt le near
-- statement:
--   The One Dim construction uses the wt le near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProfileIntegrable.lean#L36-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProfileIntegrable.lean#L36-L55

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_09.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProfileIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.OneDim
open GlobalTheory.CompanionTheory.Parseval

theorem GlobalTheory.CompanionTheory.Parseval.OneDim.wt_le_near {a l ζ : ℝ} (ha : 0 < a) (hl : l ≠ 0) (h : |ζ| < |l| / 2) :
    wt a l ζ ≤ 2 * a / |l| := by sorry

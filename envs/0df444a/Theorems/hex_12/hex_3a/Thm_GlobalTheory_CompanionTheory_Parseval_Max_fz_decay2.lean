-- Prove2me | Theorems.hex_12.hex_3a.Thm_GlobalTheory_CompanionTheory_Parseval_Max_fz_decay2
-- name    : GlobalTheory.CompanionTheory.Parseval.Max.fz_decay2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:38:25.25843+00:00
-- url     : https://prove2.me/theorems/123a666e-ee73-5f17-8747-280039fae1c6
-- title:
--   Max: fz decay2
-- statement:
--   The Max construction uses the fz decay2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParsevalBoundMax.lean#L17-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParsevalBoundMax.lean#L17-L66

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_01.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeNormCatRight
import Definitions.hex_b8.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableCatPhase
import Definitions.hex_50.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfMulBlk
import Definitions.hex_f1.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AeEqIntegralGau
import Definitions.hex_09.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProfileIntegrable
import Definitions.hex_23.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualFWeightLe
import Definitions.hex_71.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParsevalBoundMax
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.Max

theorem GlobalTheory.CompanionTheory.Parseval.Max.fz_decay2 (Φ : Sw) (N : ℕ) : ∃ C : ℝ, ∀ (A : M22) (ξ : Fin 2 → ℝ),
    (1 + ‖A‖) ^ N * ((1 + ‖ξ‖) ^ 2 * ‖fz Φ A ξ‖) ≤ C := by sorry

-- Prove2me | Theorems.hex_45.hex_35.Thm_GlobalTheory_CompanionTheory_Parseval_Ibp_main
-- name    : GlobalTheory.CompanionTheory.Parseval.Ibp.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:13:20.277477+00:00
-- url     : https://prove2.me/theorems/4535b726-e8bd-500a-b513-cdfee8607c7e
-- title:
--   Ibp: main
-- statement:
--   The Ibp construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCatPhase.lean#L150-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCatPhase.lean#L150-L153

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_b8.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableCatPhase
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.Ibp
open Ad3 Ad3.LR

theorem GlobalTheory.CompanionTheory.Parseval.Ibp.main : ∀ (Φ : Ad3.LR.Sw) (j : Fin 2), ∃ Ψ : Ad3.LR.Sw, ∀ (A : Ad3.LR.M22) (ξ : Fin 2 → ℝ),
    GlobalTheory.CompanionTheory.Parseval.fz Ψ A ξ =
      -(2 * (Real.pi : ℂ) * Complex.I * (ξ j : ℂ)) * GlobalTheory.CompanionTheory.Parseval.fz Φ A ξ := by sorry

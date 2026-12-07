-- Prove2me | Theorems.hex_3a.hex_0f.Thm_GlobalTheory_CompanionTheory_Parseval_Ibp_hasLineDerivAt_phase
-- name    : GlobalTheory.CompanionTheory.Parseval.Ibp.hasLineDerivAt_phase
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:37:36.946967+00:00
-- url     : https://prove2.me/theorems/3a0f650f-1f17-5d21-8554-f21db05a6c39
-- title:
--   Ibp: has Line Deriv At phase
-- statement:
--   The Ibp construction uses the has Line Deriv At phase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCatPhase.lean#L96-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCatPhase.lean#L96-L118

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

theorem GlobalTheory.CompanionTheory.Parseval.Ibp.hasLineDerivAt_phase (ξ : Fin 2 → ℝ) (j : Fin 2) (y : Fin 2 → ℝ) :
    HasLineDerivAt ℝ (phase ξ) (2 * (Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * phase ξ y) y
      (Pi.single j (1 : ℝ)) := by sorry

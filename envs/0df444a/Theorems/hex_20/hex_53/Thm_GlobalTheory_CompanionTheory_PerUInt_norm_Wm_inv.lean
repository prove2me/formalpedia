-- Prove2me | Theorems.hex_20.hex_53.Thm_GlobalTheory_CompanionTheory_PerUInt_norm_Wm_inv
-- name    : GlobalTheory.CompanionTheory.PerUInt.norm_Wm_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:36:03.372462+00:00
-- url     : https://prove2.me/theorems/2053ba4c-9218-5fbd-b336-0eb03fad0b54
-- title:
--   Per UInt: norm Wm inv
-- statement:
--   The Per UInt construction uses the norm Wm inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodIntegrandMajorant.lean#L71-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodIntegrandMajorant.lean#L71-L107

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
import Definitions.hex_d0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
import Definitions.hex_0e.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegralBoundOfParts
import Definitions.hex_44.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodIntegrandMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUInt

theorem GlobalTheory.CompanionTheory.PerUInt.norm_Wm_inv (k : ℕ) (h : Ad3.LR.M22) (hD : 0 < (Matrix.of h).det)
    (hc : 0 < h 0 0 ^ 2 + h 1 0 ^ 2) :
    ‖Ad3.LR.Wm k (Matrix.of h)⁻¹‖ =
      ((Matrix.of h).det / (h 0 0 ^ 2 + h 1 0 ^ 2)) ^ ((2 * (k : ℝ) - 1) / 2) *
        Real.exp (-(2 * Real.pi * ((Matrix.of h).det / (h 0 0 ^ 2 + h 1 0 ^ 2)))) := by sorry

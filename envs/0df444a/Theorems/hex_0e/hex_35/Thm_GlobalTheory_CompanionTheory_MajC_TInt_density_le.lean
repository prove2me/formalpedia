-- Prove2me | Theorems.hex_0e.hex_35.Thm_GlobalTheory_CompanionTheory_MajC_TInt_density_le
-- name    : GlobalTheory.CompanionTheory.MajC.TInt.density_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:44.993541+00:00
-- url     : https://prove2.me/theorems/0e35cc5f-e866-5198-93c3-e7b0ce5ebb29
-- title:
--   TInt: density le
-- statement:
--   The TInt construction uses the density le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralUnitPowDecayLe.lean#L38-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralUnitPowDecayLe.lean#L38-L55

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_1b.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitPowDecayLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC GlobalTheory.CompanionTheory.MajC.TInt
open Ad3.K Ad3.K.LC Ad3.K.LC.B GlobalTheory.CompanionTheory.TateC

theorem GlobalTheory.CompanionTheory.MajC.TInt.density_le (σ : ℝ) (hσ : σ < 1) (N : ℕ) (hN : 4 - 4 * σ ≤ N) (q : ℝ) (hq : 0 < q)
    (z : ℂ) (hz : z ≠ 0) :
    (‖z‖ ^ 2)⁻¹ * (‖z‖ ^ (2 * σ - 2) / (1 + ‖z⁻¹‖ * q) ^ N) ≤
      q ^ (2 * σ - 2) * kern (2 - 2 * σ) q z := by sorry

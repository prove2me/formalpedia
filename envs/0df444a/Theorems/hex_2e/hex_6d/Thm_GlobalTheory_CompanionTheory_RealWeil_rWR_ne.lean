-- Prove2me | Theorems.hex_2e.hex_6d.Thm_GlobalTheory_CompanionTheory_RealWeil_rWR_ne
-- name    : GlobalTheory.CompanionTheory.RealWeil.rWR_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:59.962673+00:00
-- url     : https://prove2.me/theorems/2e6dfb62-cf5d-5ac2-9698-b5a417f8df9e
-- title:
--   Real Weil: r WR ne
-- statement:
--   The Real Weil construction uses the r WR ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L39-L42

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_f2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierTransformMatrixSpaceInvolution
import Definitions.hex_67.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilRepresentationHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Ad3.K Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealWeil

theorem GlobalTheory.CompanionTheory.RealWeil.rWR_ne (a b d : ℝ) {c : ℝ} (hc : c ≠ 0) (Φ : ℂ → ℂ) (z : ℂ) :
    rWR a b c d Φ z = Complex.I * sgR (-c) * ((|c|⁻¹ : ℝ) : ℂ) *
      ∫ u, ee ((a * Complex.normSq z + d * Complex.normSq u - 2 * (conj z * u).re) / c) * Φ u ∂volC := by sorry

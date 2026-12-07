-- Prove2me | Theorems.hex_0e.hex_29.Thm_GlobalTheory_CompanionTheory_RealWeil_norm_Gs_le
-- name    : GlobalTheory.CompanionTheory.RealWeil.norm_Gs_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:00.508637+00:00
-- url     : https://prove2.me/theorems/0e29b2d3-620b-5133-8ee5-17cffba7e102
-- title:
--   Real Weil: norm Gs le
-- statement:
--   The Real Weil construction uses the norm Gs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L268-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L268-L308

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
open Filter Topology
open scoped FourierTransform

theorem GlobalTheory.CompanionTheory.RealWeil.norm_Gs_le {ε t : ℝ} (hε : 0 < ε) (ht : t ≠ 0) (w : ℂ) : ‖Gs ε t w‖ ≤ |t|⁻¹ := by sorry

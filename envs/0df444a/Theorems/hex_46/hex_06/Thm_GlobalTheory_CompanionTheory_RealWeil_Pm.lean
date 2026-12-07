-- Prove2me | Theorems.hex_46.hex_06.Thm_GlobalTheory_CompanionTheory_RealWeil_Pm
-- name    : GlobalTheory.CompanionTheory.RealWeil.Pm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:31.105104+00:00
-- url     : https://prove2.me/theorems/4606e12c-0f66-5324-b0e1-7af2247ab5aa
-- title:
--   Real Weil: Pm
-- statement:
--   The Real Weil construction uses the Pm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L454-L479
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L454-L479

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

theorem GlobalTheory.CompanionTheory.RealWeil.Pm {s : ℝ} (hs : s ≠ 0) (a b c d : ℝ) (h : a * d - b * c = 1) (Φ : ℂ → ℂ) (z : ℂ) :
    rWR (s * a) (s * b) (c / s) (d / s) Φ z = rWR s 0 0 s⁻¹ (rWR a b c d Φ) z := by sorry

-- Prove2me | Theorems.hex_32.hex_6a.Thm_GlobalTheory_CompanionTheory_RealWeil_rWR_m
-- name    : GlobalTheory.CompanionTheory.RealWeil.rWR_m
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:09.834239+00:00
-- url     : https://prove2.me/theorems/326a03c8-eccd-57b3-8664-3be30275a04f
-- title:
--   Real Weil: r WR m
-- statement:
--   The Real Weil construction uses the r WR m property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L429-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L429-L431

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

theorem GlobalTheory.CompanionTheory.RealWeil.rWR_m {s : ℝ} (hs : s ≠ 0) (F : ℂ → ℂ) (z : ℂ) : rWR s 0 0 s⁻¹ F z = (s : ℂ) * F ((s : ℂ) * z) := by sorry

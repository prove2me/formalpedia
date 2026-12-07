-- Prove2me | Theorems.hex_3c.hex_e0.Thm_GlobalTheory_CompanionTheory_RealWeil_integral_volC_smul
-- name    : GlobalTheory.CompanionTheory.RealWeil.integral_volC_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:11:46.72304+00:00
-- url     : https://prove2.me/theorems/3ce0bc5c-1100-5aa8-98be-35493f4d8f43
-- title:
--   Real Weil: integral vol C smul
-- statement:
--   The Real Weil construction uses the integral vol C smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L65-L70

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

theorem GlobalTheory.CompanionTheory.RealWeil.integral_volC_smul (f : ℂ → ℂ) {s : ℝ} (hs : s ≠ 0) :
    ∫ u, f ((s : ℂ) * u) ∂volC = (((s ^ 2)⁻¹ : ℝ) : ℂ) * ∫ u, f u ∂volC := by sorry

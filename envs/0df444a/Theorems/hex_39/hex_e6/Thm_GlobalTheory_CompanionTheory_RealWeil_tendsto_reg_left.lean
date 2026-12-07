-- Prove2me | Theorems.hex_39.hex_e6.Thm_GlobalTheory_CompanionTheory_RealWeil_tendsto_reg_left
-- name    : GlobalTheory.CompanionTheory.RealWeil.tendsto_reg_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:11:18.115393+00:00
-- url     : https://prove2.me/theorems/39e61e3b-0d9c-5bba-bb99-d0b3423453ae
-- title:
--   Real Weil: tendsto reg left
-- statement:
--   The Real Weil construction uses the tendsto reg left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L251-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L251-L266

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

theorem GlobalTheory.CompanionTheory.RealWeil.tendsto_reg_left {f : ℂ → ℂ} (hf : Integrable f volC) :
    Tendsto (fun ε : ℝ => ∫ y, Complex.exp (-((ε * Complex.normSq y : ℝ) : ℂ)) * f y ∂volC) (𝓝[>] 0) (𝓝 (∫ y, f y ∂volC)) := by sorry

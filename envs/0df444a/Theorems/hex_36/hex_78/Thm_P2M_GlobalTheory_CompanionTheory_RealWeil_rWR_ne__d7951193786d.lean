-- Prove2me | Theorems.hex_36.hex_78.Thm_P2M_GlobalTheory_CompanionTheory_RealWeil_rWR_ne__d7951193786d
-- name    : P2M_GlobalTheory_CompanionTheory_RealWeil_rWR_ne__d7951193786d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:11:51.839511+00:00
-- url     : https://prove2.me/theorems/36783e7e-e505-55f3-b480-f53de1d6817b
-- title:
--   P2 M Global Theory Companion Theory Real Weil r WR ne  d7951193786d: P2 M Global Theory Companion Theory Real Weil r WR ne  d7951193786d
-- statement:
--   The P2 M Global Theory Companion Theory Real Weil r WR ne  d7951193786d construction uses the P2 M Global Theory Companion Theory Real Weil r WR ne  d7951193786d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L411-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L411-L416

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

theorem P2M_GlobalTheory_CompanionTheory_RealWeil_rWR_ne__d7951193786d (a b d : ℝ) {c : ℝ} (hc : c ≠ 0) (Φ : ℂ → ℂ) (z : ℂ) :
    rWR a b c d Φ z = Complex.I * ((-c⁻¹ : ℝ) : ℂ) *
      ∫ u, ee ((a * Complex.normSq z + d * Complex.normSq u - 2 * (conj z * u).re) / c) * Φ u ∂volC := by sorry

alias «GlobalTheory».«CompanionTheory».«RealWeil».«rWR_ne'» := P2M_GlobalTheory_CompanionTheory_RealWeil_rWR_ne__d7951193786d

-- Prove2me | Theorems.hex_2d.hex_0e.Thm_P2M_GlobalTheory_CompanionTheory_RealWeil_rWR_fr__70f13a567106
-- name    : P2M_GlobalTheory_CompanionTheory_RealWeil_rWR_fr__70f13a567106
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:16.647683+00:00
-- url     : https://prove2.me/theorems/2d0ebf61-516d-5509-977d-a59f0b91dcb7
-- title:
--   P2 M Global Theory Companion Theory Real Weil r WR fr  70f13a567106: P2 M Global Theory Companion Theory Real Weil r WR fr  70f13a567106
-- statement:
--   The P2 M Global Theory Companion Theory Real Weil r WR fr  70f13a567106 construction uses the P2 M Global Theory Companion Theory Real Weil r WR fr  70f13a567106 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L418-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L418-L423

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

theorem P2M_GlobalTheory_CompanionTheory_RealWeil_rWR_fr__70f13a567106 (a b d : ℝ) {c : ℝ} (hc : c ≠ 0) (Φ : ℂ → ℂ) (z : ℂ) :
    rWR a b c d Φ z = Complex.I * ((-c⁻¹ : ℝ) : ℂ) * (ee (a / c * Complex.normSq z) *
      Fr (fun u => ee (d / c * Complex.normSq u) * Φ u) (((-c⁻¹ : ℝ) : ℂ) * z)) := by sorry

alias «GlobalTheory».«CompanionTheory».«RealWeil».«rWR_fr'» := P2M_GlobalTheory_CompanionTheory_RealWeil_rWR_fr__70f13a567106

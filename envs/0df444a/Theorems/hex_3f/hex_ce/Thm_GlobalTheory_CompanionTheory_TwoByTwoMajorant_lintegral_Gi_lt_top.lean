-- Prove2me | Theorems.hex_3f.hex_ce.Thm_GlobalTheory_CompanionTheory_TwoByTwoMajorant_lintegral_Gi_lt_top
-- name    : GlobalTheory.CompanionTheory.TwoByTwoMajorant.lintegral_Gi_lt_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:54.693475+00:00
-- url     : https://prove2.me/theorems/3fce250f-ee0e-5a33-8c67-c02aec6448b2
-- title:
--   Two By Two Majorant: lintegral Gi lt top
-- statement:
--   The Two By Two Majorant construction uses the lintegral Gi lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoByTwoMajorantIntegrable.lean#L182-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoByTwoMajorantIntegrable.lean#L182-L250

import Mathlib
import Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
import Definitions.hex_82.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoByTwoMajorantIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwoByTwoMajorant

theorem GlobalTheory.CompanionTheory.TwoByTwoMajorant.lintegral_Gi_lt_top {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    ∫⁻ q, ENNReal.ofReal (Gi σ q) < ⊤ := by sorry

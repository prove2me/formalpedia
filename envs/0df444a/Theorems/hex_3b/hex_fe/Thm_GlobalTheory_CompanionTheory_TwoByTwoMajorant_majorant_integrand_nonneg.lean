-- Prove2me | Theorems.hex_3b.hex_fe.Thm_GlobalTheory_CompanionTheory_TwoByTwoMajorant_majorant_integrand_nonneg
-- name    : GlobalTheory.CompanionTheory.TwoByTwoMajorant.majorant_integrand_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:53.826168+00:00
-- url     : https://prove2.me/theorems/3bfe689b-cb4e-5246-a6e2-2e4bb15e1450
-- title:
--   Two By Two Majorant: majorant integrand nonneg
-- statement:
--   The Two By Two Majorant construction uses the majorant integrand nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoByTwoMajorantIntegrable.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoByTwoMajorantIntegrable.lean#L67-L68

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

theorem GlobalTheory.CompanionTheory.TwoByTwoMajorant.majorant_integrand_nonneg (σ x p y u : ℝ) : 0 ≤ G0 σ x p y u := by sorry

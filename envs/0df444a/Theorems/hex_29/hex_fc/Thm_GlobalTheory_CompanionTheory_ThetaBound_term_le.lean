-- Prove2me | Theorems.hex_29.hex_fc.Thm_GlobalTheory_CompanionTheory_ThetaBound_term_le
-- name    : GlobalTheory.CompanionTheory.ThetaBound.term_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:05:17.706663+00:00
-- url     : https://prove2.me/theorems/29fc7d85-2f2b-5d48-aa44-db8db7f890d7
-- title:
--   Theta Bound: term le
-- statement:
--   The Theta Bound construction uses the term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeGaussLe.lean#L125-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeGaussLe.lean#L125-L150

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeGaussLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open UpperHalfPlane hiding I
open Complex MeasureTheory Filter Topology
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaBound

theorem GlobalTheory.CompanionTheory.ThetaBound.term_le {P : ℤ → ℂ} {ν : ℕ} (hν : ν ≤ 1) (hP0 : P 0 = 0) (hP1 : ∀ n, ‖P n‖ ≤ 1) {y : ℝ}
    (hy : 0 < y) {z : ℂ} (hz : y ≤ z.im) (n : ℤ) :
    ‖P n * (n : ℂ) ^ ν * ee ((n : ℂ) ^ 2 * z)‖ ≤ dom ν y n := by sorry

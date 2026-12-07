-- Prove2me | Theorems.hex_1f.hex_4b.Thm_GlobalTheory_CompanionTheory_ThetaBound_summable_dom_and_tsum_le
-- name    : GlobalTheory.CompanionTheory.ThetaBound.summable_dom_and_tsum_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:04:41.411623+00:00
-- url     : https://prove2.me/theorems/1f4b23dd-69d2-51c4-9035-59758ef3c178
-- title:
--   Theta Bound: summable dom and tsum le
-- statement:
--   The Theta Bound construction uses the summable dom and tsum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeGaussLe.lean#L57-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeGaussLe.lean#L57-L83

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

theorem GlobalTheory.CompanionTheory.ThetaBound.summable_dom_and_tsum_le (ν : ℕ) {y : ℝ} (hy : 0 < y) :
    Summable (dom ν y) ∧ ∑' n, dom ν y n ≤ y ^ (-((ν : ℝ) + 1) / 2) := by sorry

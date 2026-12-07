-- Prove2me | Theorems.hex_01.hex_b3.Thm_GlobalTheory_CompanionTheory_Unfolding_integral_weight
-- name    : GlobalTheory.CompanionTheory.Unfolding.integral_weight
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:32.911936+00:00
-- url     : https://prove2.me/theorems/01b39a52-c5e0-5195-909e-c4761973ab83
-- title:
--   Unfolding: integral weight
-- statement:
--   The Unfolding construction uses the integral weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentsTransferOneOne.lean#L204-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentsTransferOneOne.lean#L204-L245

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_08.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentsTransferOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory CongruenceSubgroup Filter Topology ModularGroup
open scoped MatrixGroups ModularForm Modular ENNReal
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Unfolding
variable {L : ℕ}

theorem GlobalTheory.CompanionTheory.Unfolding.integral_weight {β : ℍ → ℝ} (hβ : IsWt L β) {h : ℍ → ℂ} (hm : Measurable h) (hi : Integrable h) :
    ∫ w, ∑' γ : Gamma0 L, (β w : ℂ) * h ((γ : SL(2, ℤ)) • w) = 2 * ∫ z, h z := by sorry

-- Prove2me | Theorems.hex_01.hex_f1.Thm_GlobalTheory_CompanionTheory_HalfWeight_norm_Phi_le
-- name    : GlobalTheory.CompanionTheory.HalfWeight.norm_Phi_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:18.835874+00:00
-- url     : https://prove2.me/theorems/01f15e3b-dc0b-5a61-b032-bf95b474c6a9
-- title:
--   Half Weight: norm Phi le
-- statement:
--   The Half Weight construction uses the norm Phi le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnPhi.lean#L128-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnPhi.lean#L128-L133

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_f6.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight

theorem GlobalTheory.CompanionTheory.HalfWeight.norm_Phi_le (a b : ℝ) {σ : ℝ} (hσ : 1 < σ) {s : ℂ} (h : σ ≤ s.re + a + b) (ξ : ℝ) :
    ‖Phi (s / 2 + a) (s / 2 + b) ξ‖ ≤ ∫ t, maj σ t := by sorry

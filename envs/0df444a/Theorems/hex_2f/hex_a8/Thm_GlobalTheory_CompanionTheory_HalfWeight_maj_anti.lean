-- Prove2me | Theorems.hex_2f.hex_a8.Thm_GlobalTheory_CompanionTheory_HalfWeight_maj_anti
-- name    : GlobalTheory.CompanionTheory.HalfWeight.maj_anti
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:41.485304+00:00
-- url     : https://prove2.me/theorems/2fa8b6e2-cbd0-5cde-86cd-532b96f58706
-- title:
--   Half Weight: maj anti
-- statement:
--   The Half Weight construction uses the maj anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnPhi.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnPhi.lean#L19-L23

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

theorem GlobalTheory.CompanionTheory.HalfWeight.maj_anti {σ τ : ℝ} (h : σ ≤ τ) (t : ℝ) : maj τ t ≤ maj σ t := by sorry

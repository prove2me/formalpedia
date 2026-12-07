-- Prove2me | Theorems.hex_21.hex_83.Thm_GlobalTheory_CompanionTheory_HalfWeight_norm_half_add_le
-- name    : GlobalTheory.CompanionTheory.HalfWeight.norm_half_add_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:29.868867+00:00
-- url     : https://prove2.me/theorems/21832a55-eb59-54cb-b933-e4155724e9c7
-- title:
--   Half Weight: norm half add le
-- statement:
--   The Half Weight construction uses the norm half add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierContinuationDecay.lean#L14-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierContinuationDecay.lean#L14-L38

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_96.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFourierContinuationDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight

theorem GlobalTheory.CompanionTheory.HalfWeight.norm_half_add_le (s : ℂ) (a D L B : ℝ) (hL : L ≤ s.re) (hB : s.re ≤ B)
    (hD : |L| + |B| + |a| ≤ D) :
    ‖s / 2 + (a : ℂ)‖ ≤ 2 * (D + 1) * Real.exp (s.im ^ 2) := by sorry

-- Prove2me | Theorems.hex_2a.hex_68.Thm_GlobalTheory_CompanionTheory_HalfWeight_one_add_abs_le_two_mul_exp_sq
-- name    : GlobalTheory.CompanionTheory.HalfWeight.one_add_abs_le_two_mul_exp_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:53.732638+00:00
-- url     : https://prove2.me/theorems/2a68a9a2-363f-5d9c-a296-0658b50bf422
-- title:
--   Half Weight: one add abs le two mul exp sq
-- statement:
--   The Half Weight construction uses the one add abs le two mul exp sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierContinuationDecay.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierContinuationDecay.lean#L8-L12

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

theorem GlobalTheory.CompanionTheory.HalfWeight.one_add_abs_le_two_mul_exp_sq (x : ℝ) : 1 + |x| ≤ 2 * Real.exp (x ^ 2) := by sorry

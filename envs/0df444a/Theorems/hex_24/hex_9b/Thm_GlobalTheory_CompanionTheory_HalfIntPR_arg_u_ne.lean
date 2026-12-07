-- Prove2me | Theorems.hex_24.hex_9b.Thm_GlobalTheory_CompanionTheory_HalfIntPR_arg_u_ne
-- name    : GlobalTheory.CompanionTheory.HalfIntPR.arg_u_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:00:53.557655+00:00
-- url     : https://prove2.me/theorems/249bda27-56d4-5c17-b7d0-31adead97292
-- title:
--   Half Int PR: arg u ne
-- statement:
--   The Half Int PR construction uses the arg u ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L55-L59

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6e.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZInvLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntPR
open Complex
open UpperHalfPlane hiding I

theorem GlobalTheory.CompanionTheory.HalfIntPR.arg_u_ne {Y : ℝ} (hY : 0 < Y) (T : ℝ) : Complex.arg ((Y : ℂ) - I * (T : ℂ)) ≠ Real.pi := by sorry

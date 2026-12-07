-- Prove2me | Theorems.hex_37.hex_af.Thm_GlobalTheory_CompanionTheory_HalfIntPR_u_ne
-- name    : GlobalTheory.CompanionTheory.HalfIntPR.u_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:05.12182+00:00
-- url     : https://prove2.me/theorems/37af29b0-9903-5588-b0cb-44ef030451e8
-- title:
--   Half Int PR: u ne
-- statement:
--   The Half Int PR construction uses the u ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L42-L47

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

theorem GlobalTheory.CompanionTheory.HalfIntPR.u_ne {Y : ℝ} (hY : 0 < Y) (T : ℝ) : ((Y : ℂ) - I * (T : ℂ)) ≠ 0 := by sorry

-- Prove2me | Theorems.hex_42.hex_a1.Thm_GlobalTheory_CompanionTheory_HalfIntPR_norm_u
-- name    : GlobalTheory.CompanionTheory.HalfIntPR.norm_u
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:43.839465+00:00
-- url     : https://prove2.me/theorems/42a1572b-9232-53b6-bd05-51ec3ea952d6
-- title:
--   Half Int PR: norm u
-- statement:
--   The Half Int PR construction uses the norm u property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L34-L35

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

theorem GlobalTheory.CompanionTheory.HalfIntPR.norm_u (w : ℂ) : ‖((w.im : ℂ) - I * (w.re : ℂ))‖ = ‖w‖ := by sorry

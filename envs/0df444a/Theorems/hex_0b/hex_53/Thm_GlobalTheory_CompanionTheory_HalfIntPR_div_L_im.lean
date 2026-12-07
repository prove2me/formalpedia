-- Prove2me | Theorems.hex_0b.hex_53.Thm_GlobalTheory_CompanionTheory_HalfIntPR_div_L_im
-- name    : GlobalTheory.CompanionTheory.HalfIntPR.div_L_im
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:23.170261+00:00
-- url     : https://prove2.me/theorems/0b535fd3-fb5a-5259-bfc0-f3abdaf0c3fa
-- title:
--   Half Int PR: div L im
-- statement:
--   The Half Int PR construction uses the div L im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L104-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L104-L105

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

theorem GlobalTheory.CompanionTheory.HalfIntPR.div_L_im (z : ℍ) (L : ℕ) : (-1 / (z : ℂ) / (L : ℂ)).im = (-1 / (z : ℂ)).im / L := by sorry

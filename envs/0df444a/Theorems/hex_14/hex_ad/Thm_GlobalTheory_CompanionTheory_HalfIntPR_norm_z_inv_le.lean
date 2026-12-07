-- Prove2me | Theorems.hex_14.hex_ad.Thm_GlobalTheory_CompanionTheory_HalfIntPR_norm_z_inv_le
-- name    : GlobalTheory.CompanionTheory.HalfIntPR.norm_z_inv_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:49.79204+00:00
-- url     : https://prove2.me/theorems/14ad0a41-ac09-57de-bbe5-651fe48a4651
-- title:
--   Half Int PR: norm z inv le
-- statement:
--   The Half Int PR construction uses the norm z inv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L107-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L107-L108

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

theorem GlobalTheory.CompanionTheory.HalfIntPR.norm_z_inv_le (z : ℍ) : ‖(z : ℂ)‖⁻¹ ≤ Ht z := by sorry

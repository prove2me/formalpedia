-- Prove2me | Theorems.hex_0c.hex_be.Thm_GlobalTheory_CompanionTheory_HalfIntWeight_hasSum_symCoeff
-- name    : GlobalTheory.CompanionTheory.HalfIntWeight.hasSum_symCoeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:49.099629+00:00
-- url     : https://prove2.me/theorems/0cbe2e0e-9b46-51d8-b240-56c99e5d7924
-- title:
--   Half Int Weight: has Sum sym Coeff
-- statement:
--   The Half Int Weight construction uses the has Sum sym Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSymCoeffLe.lean#L36-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSymCoeffLe.lean#L36-L93

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_5f.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSymCoeffLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntWeight
open Finset

theorem GlobalTheory.CompanionTheory.HalfIntWeight.hasSum_symCoeff {r X : ℂ} (hr : ‖r‖ = 1) (hX : ‖X‖ < 1) :
    HasSum (fun j : ℕ => symCoeff r j * X ^ j) ((1 + X) / ((1 - r * X) * (1 - r⁻¹ * X))) := by sorry

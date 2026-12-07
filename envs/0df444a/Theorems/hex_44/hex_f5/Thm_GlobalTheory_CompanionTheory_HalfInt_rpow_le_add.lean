-- Prove2me | Theorems.hex_44.hex_f5.Thm_GlobalTheory_CompanionTheory_HalfInt_rpow_le_add
-- name    : GlobalTheory.CompanionTheory.HalfInt.rpow_le_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:37.406859+00:00
-- url     : https://prove2.me/theorems/44f5adae-9a87-5d06-9276-4d0a16cccf83
-- title:
--   Half Int: rpow le add
-- statement:
--   The Half Int construction uses the rpow le add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HalfIntegralEisensteinContinuation.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HalfIntegralEisensteinContinuation.lean#L15-L27

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_38.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HalfIntegralEisensteinContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3 Ad3.S Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt

theorem GlobalTheory.CompanionTheory.HalfInt.rpow_le_add {e : ℝ} {A : ℕ} (h : |e| ≤ A) {y : ℝ} (hy : 0 < y) :
    y ^ e ≤ y ^ A + y⁻¹ ^ A := by sorry

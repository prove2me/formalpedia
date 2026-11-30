-- Prove2me | Theorems.hex_2a.hex_94.Thm_GlobalTheory_det_affine_eval
-- name    : GlobalTheory.det_affine_eval
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:20:29.441524+00:00
-- url     : https://prove2.me/theorems/2a94e69a-fa74-4857-9a79-daf6aaf50e17
-- title:
--   Global Theory: det affine eval
-- statement:
--   The Global Theory construction uses the det affine eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNatCoeffsDetSumSmulNeZero.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNatCoeffsDetSumSmulNeZero.lean#L7-L13

import Mathlib
import Definitions.hex_fd.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNatCoeffsDetSumSmulNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Polynomial
open GlobalTheory

theorem GlobalTheory.det_affine_eval {K : Type} [Field K] {m : ℕ} (U V : Matrix (Fin m) (Fin m) K) (t : K) :
    ((X : K[X]) • V.map C + U.map C).det.eval t = (U + t • V).det := by sorry

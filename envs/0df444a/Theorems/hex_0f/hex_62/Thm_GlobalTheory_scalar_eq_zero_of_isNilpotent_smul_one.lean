-- Prove2me | Theorems.hex_0f.hex_62.Thm_GlobalTheory_scalar_eq_zero_of_isNilpotent_smul_one
-- name    : GlobalTheory.scalar_eq_zero_of_isNilpotent_smul_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:34:57.125142+00:00
-- url     : https://prove2.me/theorems/0f62d169-5dfc-5667-b7f5-3d7ae458be52
-- title:
--   Global Theory: scalar eq zero of is Nilpotent smul one
-- statement:
--   The Global Theory construction uses the scalar eq zero of is Nilpotent smul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilpotentTwistCharacterContinuous.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilpotentTwistCharacterContinuous.lean#L7-L13

import Mathlib
import Definitions.hex_b2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentTwistCharacterContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Matrix

theorem GlobalTheory.scalar_eq_zero_of_isNilpotent_smul_one {d : ℕ} (hd : 0 < d) {c : ℂ}
    (h : IsNilpotent (c • (1 : Matrix (Fin d) (Fin d) ℂ))) : c = 0 := by sorry

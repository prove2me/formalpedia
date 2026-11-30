-- Prove2me | Theorems.hex_1f.hex_33.Thm_GlobalTheory_ExpCount_pow_val_add_natCast
-- name    : GlobalTheory.ExpCount.pow_val_add_natCast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:07:33.231698+00:00
-- url     : https://prove2.me/theorems/1f33981a-b7ad-4d90-ae01-d9fdcf4166fa
-- title:
--   Exp Count: pow val add nat Cast
-- statement:
--   The Exp Count construction uses the pow val add nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardExponentTuplesModEqOneOfPrimeNotDvd.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardExponentTuplesModEqOneOfPrimeNotDvd.lean#L47-L50

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_34.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardExponentTuplesModEqOneOfPrimeNotDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.ExpCount

theorem GlobalTheory.ExpCount.pow_val_add_natCast {M N : ℕ} [NeZero N] (Q : ZMod M) (hQ : Q ^ N = 1) (x : ZMod N) (n : ℕ) :
    Q ^ (x + (n : ZMod N)).val = Q ^ x.val * Q ^ n := by sorry

-- Prove2me | Theorems.hex_01.hex_67.Thm_GlobalTheory_ConjugateNegativeSquare_conj_eq_neg_of_sq_eq_neg_nat
-- name    : GlobalTheory.ConjugateNegativeSquare.conj_eq_neg_of_sq_eq_neg_nat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:49:25.2139+00:00
-- url     : https://prove2.me/theorems/0167eb34-e7ae-5b04-931d-d0cd82283c81
-- title:
--   Conjugate Negative Square: conj eq neg of sq eq neg nat
-- statement:
--   The Conjugate Negative Square construction uses the conj eq neg of sq eq neg nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjEqNegOfSqEqNegNat.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjEqNegOfSqEqNegNat.lean#L10-L29

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjEqNegOfSqEqNegNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjugateNegativeSquare
open NumberField

theorem GlobalTheory.ConjugateNegativeSquare.conj_eq_neg_of_sq_eq_neg_nat (z : ℂ) (d : ℕ) (h : z ^ 2 = -(d : ℂ)) :
    (starRingEnd ℂ) z = -z := by sorry

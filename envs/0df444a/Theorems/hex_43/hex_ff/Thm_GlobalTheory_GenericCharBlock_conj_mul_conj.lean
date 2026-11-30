-- Prove2me | Theorems.hex_43.hex_ff.Thm_GlobalTheory_GenericCharBlock_conj_mul_conj
-- name    : GlobalTheory.GenericCharBlock.conj_mul_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:52:34.322903+00:00
-- url     : https://prove2.me/theorems/43ff4907-51e6-4fef-a5d4-a8f906571fe2
-- title:
--   Generic Char Block: conj mul conj
-- statement:
--   The Generic Char Block construction uses the conj mul conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockUpperOfGenericCharacter.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockUpperOfGenericCharacter.lean#L54-L57

import Mathlib
import Definitions.hex_b4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperOfGenericCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.GenericCharBlock
open Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.GenericCharBlock.conj_mul_conj (B Bi X Y : Matrix ι ι K) (h : Bi * B = 1) :
    (B * X * Bi) * (B * Y * Bi) = B * (X * Y) * Bi := by sorry

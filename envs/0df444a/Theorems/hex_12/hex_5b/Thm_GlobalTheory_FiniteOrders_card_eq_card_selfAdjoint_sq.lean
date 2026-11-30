-- Prove2me | Theorems.hex_12.hex_5b.Thm_GlobalTheory_FiniteOrders_card_eq_card_selfAdjoint_sq
-- name    : GlobalTheory.FiniteOrders.card_eq_card_selfAdjoint_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:33:24.905299+00:00
-- url     : https://prove2.me/theorems/125b8728-78cd-49ca-acb3-6cbafd2125d1
-- title:
--   Finite Orders: card eq card self Adjoint sq
-- statement:
--   The Finite Orders construction uses the card eq card self Adjoint sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L11-L36

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {K : Type*} [Field K] [StarRing K]

theorem GlobalTheory.FiniteOrders.card_eq_card_selfAdjoint_sq (hs : ∃ a : K, star a ≠ a) :
    Nat.card K = Nat.card (selfAdjoint K) ^ 2 := by sorry

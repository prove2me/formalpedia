-- Prove2me | Theorems.hex_17.hex_53.Thm_GlobalTheory_FiniteOrders_card_norm_eq_one
-- name    : GlobalTheory.FiniteOrders.card_norm_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:45:50.199438+00:00
-- url     : https://prove2.me/theorems/17539738-0af5-4b2a-bc2c-4a2678b0642d
-- title:
--   Finite Orders: card norm eq one
-- statement:
--   The Finite Orders construction uses the card norm eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L125-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L125-L153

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

theorem GlobalTheory.FiniteOrders.card_norm_eq_one [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2) (hs : ∃ a : K, star a ≠ a) :
    Nat.card {u : K // u * star u = 1} = q + 1 := by sorry

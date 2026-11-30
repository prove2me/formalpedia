-- Prove2me | Theorems.hex_3a.hex_82.Thm_GlobalTheory_FiniteOrderUnipotent_kill_mul
-- name    : GlobalTheory.FiniteOrderUnipotent.kill_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:33:21.317103+00:00
-- url     : https://prove2.me/theorems/3a82bd12-a89a-43b4-964b-12bc02e225c0
-- title:
--   Finite Order Unipotent: kill mul
-- statement:
--   The Finite Order Unipotent construction uses the kill mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L52-L57

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FiniteOrderUnipotent
open Finset
variable {A : Type} [AddCommGroup A]

theorem GlobalTheory.FiniteOrderUnipotent.kill_mul {g k : ℕ} (N P : AddMonoid.End A) (hc : Commute N P)
    (hk : ∀ x : A, g • x = 0 → (N ^ k) x = 0) : ∀ x : A, g • x = 0 → ((N * P) ^ k) x = 0 := by sorry

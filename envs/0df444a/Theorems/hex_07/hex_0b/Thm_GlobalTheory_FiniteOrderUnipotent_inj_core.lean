-- Prove2me | Theorems.hex_07.hex_0b.Thm_GlobalTheory_FiniteOrderUnipotent_inj_core
-- name    : GlobalTheory.FiniteOrderUnipotent.inj_core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:35:27.804912+00:00
-- url     : https://prove2.me/theorems/070b5b45-d772-4203-9f65-f4f2fa7188a2
-- title:
--   Finite Order Unipotent: inj core
-- statement:
--   The Finite Order Unipotent construction uses the inj core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L20-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L20-L47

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

theorem GlobalTheory.FiniteOrderUnipotent.inj_core {g : ℕ} (hprim : ∀ x : A, ∃ j : ℕ, g ^ j • x = 0)
    (N Z : AddMonoid.End A) (hc : Commute N Z) (k c : ℕ) (hcg : Nat.Coprime c g)
    (hk : ∀ x : A, g • x = 0 → (N ^ k) x = 0) :
    ∀ x : A, c • x = N (Z x) → x = 0 := by sorry

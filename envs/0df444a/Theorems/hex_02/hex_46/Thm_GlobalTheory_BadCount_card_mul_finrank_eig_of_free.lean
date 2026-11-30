-- Prove2me | Theorems.hex_02.hex_46.Thm_GlobalTheory_BadCount_card_mul_finrank_eig_of_free
-- name    : GlobalTheory.BadCount.card_mul_finrank_eig_of_free
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:28:43.632764+00:00
-- url     : https://prove2.me/theorems/0246931f-cc8c-58a7-bd45-e98f42dc9a8b
-- title:
--   Bad Count: card mul finrank eig of free
-- statement:
--   The Bad Count construction uses the card mul finrank eig of free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardMulFinrankCharacterSpaceOfFreePermutedSumman.lean#L17-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardMulFinrankCharacterSpaceOfFreePermutedSumman.lean#L17-L60

import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_41.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardMulFinrankCharacterSpaceOfFreePermutedSumman
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
open GlobalTheory GlobalTheory.BadCount

theorem GlobalTheory.BadCount.card_mul_finrank_eig_of_free : ∀ (K Γ V X : Type) [Field K] [CharZero K] [Group Γ] [Finite Γ] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype X] [DecidableEq X] (ρ : Representation K Γ V) (H : Subgroup Γ) [MulAction H X], (∀ (h : H) (x : X), h • x = x → h = 1) → ∀ (A : X → Submodule K V), DirectSum.IsInternal A → (∀ (h : H) (x : X), ∀ v ∈ A x, ρ h v ∈ A (h • x)) → ∀ (Hb : Subgroup Γ), Hb ≤ H → ∀ lam : Hb →* Kˣ, Nat.card Hb * finrank K (eig ρ Hb lam) = finrank K V := by sorry

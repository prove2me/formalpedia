-- Prove2me | Theorems.hex_04.hex_f6.Thm_GlobalTheory_T_diagonal_block_conj_unipotent
-- name    : GlobalTheory.T.diagonal_block_conj_unipotent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:15:51.535135+00:00
-- url     : https://prove2.me/theorems/04f6f14f-a511-5f45-a899-5240210c0baf
-- title:
--   T: diagonal block conj unipotent
-- statement:
--   The T construction uses the diagonal block conj unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockConjUnipotentStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockConjUnipotentStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b7.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockConjUnipotent
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_73.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockConjUnipotentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.diagonal_block_conj_unipotent : ∀ (R : Type) [CommRing R] (n o₁ o₂ p q : ℕ), (o₁ + p ≤ o₂ ∨ o₂ + q ≤ o₁) → o₁ + p ≤ n → o₂ + q ≤ n → (∀ (g : GL (Fin p) R) (X : Matrix (Fin p) (Fin q) R), dg n o₁ g * uni n o₁ o₂ X = uni n o₁ o₂ (g.val * X) * dg n o₁ g) ∧ (∀ (g : GL (Fin q) R) (X : Matrix (Fin p) (Fin q) R), uni n o₁ o₂ X * dg n o₂ g = dg n o₂ g * uni n o₁ o₂ (X * g.val)) ∧ (∀ (a : GL (Fin p) R) (b : GL (Fin q) R), dg n o₁ a * dg n o₂ b = dg n o₂ b * dg n o₁ a) := by sorry

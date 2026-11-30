-- Prove2me | Theorems.hex_32.hex_7d.Thm_GlobalTheory_exists_order_integers_mul_finite_index
-- name    : GlobalTheory.exists_order_integers_mul_finite_index
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:25:47.967637+00:00
-- url     : https://prove2.me/theorems/327d0e1e-ce6e-567b-b7fc-ac6375e119ca
-- title:
--   Global Theory: exists order integers mul finite index
-- statement:
--   The Global Theory construction uses the exists order integers mul finite index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTChartExistsHolds.lean#L6-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTChartExistsHolds.lean#L6-L70

import Mathlib
import Definitions.hex_11.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTChartExistsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.exists_order_integers_mul_finite_index (F B : Type) [Field F] [NumberField F] [Ring B]
    [Algebra F B] [Algebra ℚ B] [IsScalarTower ℚ F B] (OB : Subring B) (hfin : Module.Finite ℤ OB)
    (hsat : ∀ b : B, ∃ m : ℕ, 0 < m ∧ (m : B) * b ∈ OB) :
    ∃ Λ : Subring B, OB ≤ Λ ∧ (∀ a : NumberField.RingOfIntegers F, algebraMap F B (a : F) ∈ Λ) ∧
      Module.Finite ℤ Λ ∧ ∃ N : ℕ, 0 < N ∧ ∀ x ∈ Λ, (N : B) * x ∈ OB := by sorry

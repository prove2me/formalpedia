-- Prove2me | Theorems.hex_12.hex_c3.Thm_BN_IsCompletelyPositive_exists_repr_card_le
-- name    : BN.IsCompletelyPositive.exists_repr_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:49.893975+00:00
-- url     : https://prove2.me/theorems/12c325b5-486a-5160-9fee-70b6f4ee45e1
-- title:
--   Is Completely Positive: exists repr card le
-- statement:
--   The Is Completely Positive construction uses the exists repr card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L168-L174
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L168-L174

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
set_option autoImplicit true
open Matrix Set Filter
open scoped Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false

theorem BN.IsCompletelyPositive.exists_repr_card_le {C : Matrix n n ℝ}
    (hC : IsCompletelyPositive C) :
    ∃ q ≤ Fintype.card n * Fintype.card n, ∃ p : Fin q → n → ℝ,
      (∀ a i, 0 ≤ p a i) ∧ C = ∑ a, vecMulVec (p a) (p a) := by sorry

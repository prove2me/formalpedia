-- Prove2me | Theorems.hex_34.hex_31.Thm_PvsNP_card_le_of_boolean_moment_rule
-- name    : PvsNP.card_le_of_boolean_moment_rule
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T10:13:35.569381+00:00
-- url     : https://prove2.me/theorems/3431ca0d-8033-5b0a-832a-79f0e3d882f0
-- title:
--   Boolean query lower bound for an exact extension-field moment rule
-- statement:
--   Let a finite family of monomial supports be closed under taking subsets. Fix a point over a field with each coordinate different from zero and one. A linear rule using weighted evaluations at Boolean points that reproduces the evaluation of each union monomial of two supports in the family needs at least as many Boolean points as there are supports in the family, counting repeat queries.
-- source:
--   The rank of union moments for Boolean-to-extension evaluation in PvsNPExtensionMomentRank.lean.

import Mathlib

set_option autoImplicit false

theorem PvsNP.card_le_of_boolean_moment_rule {I F : Type} [DecidableEq I] [Field F] {Query : Type} [Fintype Query]
    (family : Finset (Finset I)) (downward : ∀ s ∈ family, ∀ t ⊆ s, t ∈ family)
    (a : I → F) (notZero : ∀ i, a i ≠ 0) (notOne : ∀ i, a i ≠ 1)
    (b : Query → I → Bool) (w : Query → F)
    (rep : ∀ s t : ↥family, (∏ i ∈ s.val ∪ t.val, a i) =
      ∑ q, w q * (if ∀ i ∈ s.val ∪ t.val, b q i = true then (1 : F) else 0)) :
    family.card ≤ Fintype.card Query := by sorry

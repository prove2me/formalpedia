-- Prove2me | Theorems.hex_3b.hex_4a.Thm_Kahana2026_algorithm_of_eligible
-- name    : Kahana2026.algorithm_of_eligible
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:02:50.619608+00:00
-- url     : https://prove2.me/theorems/3b4ae082-884f-56b8-aeee-5221191c2e4a
-- title:
--   Theorem 1 given an eligible outcome
-- statement:
--   If some outcome is eligible, Algorithm 1 on a complete enumeration returns the first eligible welfare maximizer, and it satisfies Prop1, RRS and PO.
-- source:
--   I. Kahana, An Algorithm for Fair and Pareto Optimal Public Decisions, arXiv:2612.24407 (2026), Theorem 1, Steps 1, 3 and 4

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib

namespace Kahana2026

open Finset

theorem algorithm_of_eligible {I : Type} [Fintype I] [Nonempty I] {m : ℕ} [NeZero m]
    {A : Fin m → Type} [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)]
    (u : I → (t : Fin m) → A t → ℝ) (hu : ∀ i t a, 0 ≤ u i t a)
    (order : List (Outcome A)) (hall : ∀ c, c ∈ order) (hex : ∃ c, Eligible u c) :
    ∃ c, algorithm u order = some c ∧ Eligible u c ∧
      (∀ b, Eligible u b → welfare u b ≤ welfare u c) ∧
      (∃ l r, order = l ++ c :: r ∧ ∀ b ∈ l, Eligible u b → welfare u b < welfare u c) ∧
      Prop1 u c ∧ RRS u c ∧ PO u c := by
  sorry

end Kahana2026

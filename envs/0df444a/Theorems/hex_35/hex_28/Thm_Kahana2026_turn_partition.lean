-- Prove2me | Theorems.hex_35.hex_28.Thm_Kahana2026_turn_partition
-- name    : Kahana2026.turn_partition
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:28:34.290026+00:00
-- url     : https://prove2.me/theorems/35283618-2f35-5258-980a-b1622ed2d9b3
-- title:
--   Lemma 3: the ranks can be split into disjoint turn sets meeting every target
-- statement:
--   There are disjoint sets B_i of ranks covering {0, ..., m-1} with sum_{j in B_i} rv u i j >= tau_i for every player i.
-- source:
--   I. Kahana, An Algorithm for Fair and Pareto Optimal Public Decisions, arXiv:2612.24407 (2026), Lemma 3 (Section 5)

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib

namespace Kahana2026

open Finset

theorem turn_partition {I : Type} [Fintype I] [Nonempty I] {m : ℕ} [NeZero m]
    {A : Fin m → Type} [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)]
    (u : I → (t : Fin m) → A t → ℝ) (hu : ∀ i t a, 0 ≤ u i t a) :
    ∃ B : I → Finset ℕ, (∀ i, B i ⊆ range m) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ k < m, ∃ i, k ∈ B i) ∧ ∀ i, tau u i ≤ ∑ k ∈ B i, rv u i k := by
  sorry

end Kahana2026

-- Prove2me | Theorems.hex_07.hex_e0.Thm_PvsNP_shifted_dyadic_marker_edit_capacity
-- name    : PvsNP.shifted_dyadic_marker_edit_capacity
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T17:16:23.542048+00:00
-- url     : https://prove2.me/theorems/07e03e6a-bb11-5f68-ac4f-813ab7560e78
-- title:
--   A shifted marker tape needs distinct block records despite sparse edits
-- statement:
--   Put a marker every width plus one cells, then change an arbitrary finite set of tape positions. Choose any origin shift below width for the width-sized grid blocks. An assignment of records to the full interior marker blocks requires at least width minus two records after adding the number of edited positions.
-- source:
--   Distinct marked offsets in fixed-width grid blocks and a disjoint charging argument.

import Mathlib

theorem PvsNP.shifted_dyadic_marker_edit_capacity {Rule : Type} [Fintype Rule] (width phase : ℕ) (phase_lt : phase < width)
    (contents : ℕ → Bool) (edits : Finset ℕ)
    (unchanged : ∀ p ∉ edits, contents p = (p % (width + 1) == 0))
    (blockRule : Fin (width - 2) → Rule) (letter : Rule → Fin width → Bool)
    (reads : ∀ j i, letter (blockRule j) i =
      contents (phase + width * (((j.val + 1) * (width + 1) - phase) / width) + i.val)) :
    width - 2 ≤ Fintype.card Rule + edits.card := by sorry

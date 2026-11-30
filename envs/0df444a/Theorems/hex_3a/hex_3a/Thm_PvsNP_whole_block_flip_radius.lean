-- Prove2me | Theorems.hex_3a.hex_3a.Thm_PvsNP_whole_block_flip_radius
-- name    : PvsNP.whole_block_flip_radius
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T19:42:32.673993+00:00
-- url     : https://prove2.me/theorems/3a3a876e-3f37-48f7-b1ff-bb8f22ebd410
-- title:
--   Exact distance test with both whole-block flips and individual errors
-- statement:
--   Two bit strings have distances specified on equal-sized blocks. Suppose the individual-error budget is smaller than half the block length. One can meet that budget with at most a given number of whole-block complements exactly when at most that many blocks have distance strictly above half their length and the sum of the cheaper orientation costs meets the individual-error budget.
-- source:
--   Exact final scoring of the one-work-tape decoder for block and point errors.

import Mathlib

theorem PvsNP.whole_block_flip_radius {Block : Type*} [DecidableEq Block]
    (blocks : Finset Block) (distance : Block → ℕ) (width flips errors : ℕ)
    (valid : ∀ i ∈ blocks, distance i ≤ width)
    (separated : 2 * errors < width) :
    (∃ changed : Finset Block, changed ⊆ blocks ∧ changed.card ≤ flips ∧
      (∑ i ∈ blocks, if i ∈ changed then width - distance i else distance i) ≤ errors) ↔
    (blocks.filter (fun i => width < 2 * distance i)).card ≤ flips ∧
      (∑ i ∈ blocks, min (distance i) (width - distance i)) ≤ errors := by sorry

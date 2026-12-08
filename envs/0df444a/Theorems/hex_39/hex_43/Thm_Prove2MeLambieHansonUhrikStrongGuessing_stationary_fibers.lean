-- Prove2me | Theorems.hex_39.hex_43.Thm_Prove2MeLambieHansonUhrikStrongGuessing_stationary_fibers
-- name    : Prove2MeLambieHansonUhrikStrongGuessing.stationary_fibers
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:47:32.048634+00:00
-- url     : https://prove2.me/theorems/39437548-38d5-5811-864c-493481f6aa55
-- title:
--   A single ladder system works for every bounded-parameter sequence and coloring
-- statement:
--   There is a ladder system on the countable limit ordinals that for every sequence of normalized types with uniformly bounded depth and lower reach, and every countable coloring, has two disjoint stationary sets of one color whose full prefixes are fixed and interleave as prescribed up to role exchange. [Original source](https://arxiv.org/pdf/2312.01828#page=15) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/lambie-hanson-uhrik-disjoint-type-guessing/STRONG-GUESSING.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/lambie-hanson-uhrik-disjoint-type-guessing/REVIEW.md)
-- source:
--   Lambie-Hanson–Uhrik, Question 6.1 and Definition 2.6, later ZFC two-parameter theorem, https://arxiv.org/pdf/2312.01828#page=15

import Definitions.hex_e0.hex_25.Def_Prove2MeLambieHansonUhrikStrongGuessing

open Prove2MeLambieHansonUhrikStrongGuessing

open scoped BigOperators

theorem Prove2MeLambieHansonUhrikStrongGuessing.stationary_fibers :
    ∃ C : O → ℕ → O, LadderSystem C ∧
    ∀ width : ℕ → ℕ, ∀ words : ℕ → List Bool, ValidTypes width words → BoundedTypes words →
      ∀ color : O → ℕ, ∃ k : ℕ, ∃ A B : Set O, Stationary A ∧ Stationary B ∧ Disjoint A B ∧
        ∃ a b : Fin (width k) → O,
          (∀ α ∈ A, Limit α ∧ color α=k ∧ ∀ i : Fin (width k), C α i.val=a i) ∧
          (∀ β ∈ B, Limit β ∧ color β=k ∧ ∀ i : Fin (width k), C β i.val=b i) ∧
          (Interleaves a b (words k) ∨ Interleaves b a (words k)) := by sorry

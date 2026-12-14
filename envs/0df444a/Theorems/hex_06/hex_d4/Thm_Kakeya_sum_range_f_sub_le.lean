-- Prove2me | Theorems.hex_06.hex_d4.Thm_Kakeya_sum_range_f_sub_le
-- name    : Kakeya.sum_range_f_sub_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:40:43.264189+00:00
-- url     : https://prove2.me/theorems/06d48b9c-b0ea-5542-804f-9134d3d41c2e
-- title:
--   sum range f sub le — A general reindexing: the "left half" of a distance sum is dominated by `∑_{k ∈ Icc 1 N}`
-- statement:
--   A general reindexing: the "left half" of a distance sum is dominated by `∑_{k ∈ Icc 1 N}`.
--
--   **Formalization Note** This is the `Kakeya.sum_range_f_sub_le` component of the supplied planar Kakeya development; the formal statement retains its full source hypotheses and normalization.
-- source:
--   Supplied local Lean development `Kakeya/RowSum.lean`, lines 130–149. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

/-
Kakeya/RowSum.lean

The row-sum bound for the tube matrix: for the `N` equally spaced directions `πi/N`, the total
length of the intersections of a fixed tube with all the others is `≲ h²N(1+log N)`.
This is the input to the Schur bound for the Kakeya operator.
-/
import Mathlib


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

lemma Kakeya.sum_range_f_sub_le {i N : ℕ} (hiN : i ≤ N) (f : ℕ → ℝ)
    (hf : ∀ k ∈ Finset.Icc 1 N, 0 ≤ f k) :
    ∑ j ∈ Finset.range i, f (i - j) ≤ ∑ k ∈ Finset.Icc 1 N, f k := by sorry

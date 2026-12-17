-- Prove2me | solution 1 for Sublemma.MO.mo_352095
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:46:02.485812+00:00
-- url     : https://prove2.me/submissions/966bca65-617c-46dd-8192-19464cdf21d3

import Mathlib
import Definitions.hex_7a.hex_34.Def_Sublemma_Rem_mo_352095

set_option autoImplicit false

open Problem

-- Sum over the first side before enumerating the opposite side.
private def grid (n : ℕ) := Finset.range n ×ˢ Finset.range n

private def completions (n : ℕ) (p q : ℕ × ℕ) : ℕ :=
  ((grid n ×ˢ grid n).filter fun rs => isRect p q rs.1 rs.2).card

private def total (n : ℕ) (side : ℕ × ℕ → ℕ × ℕ → Bool) : ℕ :=
  ∑ p ∈ grid n, ∑ q ∈ grid n, if side p q then completions n p q else 0

private theorem count_by_side (n : ℕ) (side : ℕ × ℕ → ℕ × ℕ → Bool) :
    labelled n side = total n side := by
  unfold labelled total
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  cases h : side p q <;> simp [h, completions, grid]

private theorem axis4 : total 4 axisSide = 288 := by decide +kernel
private theorem diag4 : total 4 diagSide = 48 := by decide +kernel

theorem solution : ∀ n ∈ Finset.Icc 2 4,
    labelled n axisSide = 8 * (n.choose 2) ^ 2 ∧
    12 * labelled n diagSide = 8 * (n * (n - 1) ^ 2 * (n - 2)) := by
  intro n hn
  rw [count_by_side, count_by_side]
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hn
  interval_cases n
  · decide +kernel
  · decide +kernel
  · rw [axis4, diag4]
    decide

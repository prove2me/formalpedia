-- Prove2me | solution 1 for CollatzFrontier.syracuse_cycle_min_ge_two_thousand_eleven_final
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T04:39:56.652068+00:00
-- url     : https://prove2.me/submissions/391253cf-116a-46ac-9dda-96eddb4ef5de

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep

open Nat

namespace CollatzFrontier

/-- For every candidate `m = 4 j + 3` with `3 <= m < 2011`, the number of Syracuse steps after
which the accelerated orbit first drops strictly below `m`.  The list is indexed by
`j = (m - 3) / 4`, i.e. by `(m - 3) / 4` for candidates congruent to `3` mod `4`. -/
def syrIterTable : List Nat :=
  [2, 4, 3, 4, 2, 3, 37, 35, 2, 5, 3, 34, 2, 3, 4, 34, 2, 32, 3, 5, 2, 3, 28, 5, 2, 26, 3, 19, 2, 3, 5,
  9, 2, 4, 3, 4, 2, 3, 25, 13, 2, 18, 3, 5, 2, 3, 4, 8, 2, 5, 3, 8, 2, 3, 5, 19, 2, 7, 3, 12, 2, 3,
  17, 8, 2, 4, 3, 4, 2, 3, 15, 6, 2, 5, 3, 8, 2, 3, 4, 13, 2, 13, 3, 5, 2, 3, 6, 5, 2, 10, 3, 6, 2, 3,
  5, 7, 2, 4, 3, 4, 2, 3, 9, 9, 2, 6, 3, 5, 2, 3, 4, 25, 2, 5, 3, 7, 2, 3, 5, 10, 2, 12, 3, 17, 2, 3,
  6, 11, 2, 4, 3, 4, 2, 3, 8, 8, 2, 5, 3, 10, 2, 3, 4, 6, 2, 6, 3, 5, 2, 3, 10, 5, 2, 7, 3, 8, 2, 3,
  5, 14, 2, 4, 3, 4, 2, 3, 15, 24, 2, 8, 3, 5, 2, 3, 4, 51, 2, 5, 3, 8, 2, 3, 5, 6, 2, 15, 3, 13, 2,
  3, 12, 10, 2, 4, 3, 4, 2, 3, 17, 8, 2, 5, 3, 6, 2, 3, 4, 9, 2, 9, 3, 5, 2, 3, 10, 5, 2, 22, 3, 7, 2,
  3, 5, 15, 2, 4, 3, 4, 2, 3, 6, 23, 2, 7, 3, 5, 2, 3, 4, 13, 2, 5, 3, 6, 2, 3, 5, 16, 2, 6, 3, 13, 2,
  3, 7, 11, 2, 4, 3, 4, 2, 3, 15, 50, 2, 5, 3, 8, 2, 3, 4, 7, 2, 9, 3, 5, 2, 3, 14, 5, 2, 12, 3, 8, 2,
  3, 5, 9, 2, 4, 3, 4, 2, 3, 10, 10, 2, 8, 3, 5, 2, 3, 4, 8, 2, 5, 3, 7, 2, 3, 5, 8, 2, 12, 3, 16, 2,
  3, 9, 14, 2, 4, 3, 4, 2, 3, 21, 6, 2, 5, 3, 8, 2, 3, 4, 14, 2, 10, 3, 5, 2, 3, 6, 5, 2, 24, 3, 6, 2,
  3, 5, 51, 2, 4, 3, 4, 2, 3, 7, 12, 2, 6, 3, 5, 2, 3, 4, 19, 2, 5, 3, 15, 2, 3, 5, 13, 2, 12, 3, 10,
  2, 3, 6, 10, 2, 4, 3, 4, 2, 3, 8, 8, 2, 5, 3, 49, 2, 3, 4, 6, 2, 6, 3, 5, 2, 3, 10, 5, 2, 27, 3, 7,
  2, 3, 5, 15, 2, 4, 3, 4, 2, 3, 11, 20, 2, 7, 3, 5, 2, 3, 4, 8, 2, 5, 3, 22, 2, 3, 5, 6, 2, 13, 3, 9,
  2, 3, 7, 11, 2, 4, 3, 4, 2, 3, 38, 7, 2, 5, 3, 6, 2, 3, 4, 7, 2, 14, 3, 5, 2, 3, 11, 5, 2, 15, 3, 9,
  2, 3, 5, 13, 2, 4, 3, 4, 2, 3, 6, 16, 2, 16, 3, 5, 2, 3, 4, 8, 2, 5, 3, 6, 2, 3]

/-- Step count attached to a candidate; `0` is a sentinel outside the tabulated range. -/
def syrIter (m : Nat) : Nat := syrIterTable.getD ((m - 3) / 4) 0

/-- Kernel-checked descent certificate: every odd candidate below `2011` that is `3` mod `4`
reaches a value strictly below itself in the recorded number of steps. -/
theorem syr_three_mod_four_descent :
    ∀ m < 2011, 3 ≤ m → m % 4 = 3 → syracuseStep^[syrIter m] m < m := by
  decide +kernel

/-- On an input `m > 1` that is `1` mod `4`, one Syracuse step already decreases. -/
theorem syr_step_lt_of_mod_four_eq_one {m : Nat} (hm : 1 < m) (h : m % 4 = 1) :
    syracuseStep m < m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 1 := ⟨m / 4, by omega⟩
  have hsplit : ordCompl[2] (3 * (4 * j + 1) + 1)
      = ordCompl[2] 4 * ordCompl[2] (3 * j + 1) := by
    rw [show 3 * (4 * j + 1) + 1 = 4 * (3 * j + 1) by ring, ordCompl_mul]
  have hfour : ordCompl[2] (4 : Nat) = 1 := by
    rw [show (4 : Nat) = 2 ^ 2 by norm_num, ordCompl_self_pow Nat.prime_two]
  have hshape : syracuseStep (4 * j + 1) = ordCompl[2] (3 * j + 1) := by
    simp only [syracuseStep, hsplit, hfour, one_mul]
  have hle : ordCompl[2] (3 * j + 1) ≤ 3 * j + 1 := ordCompl_le _ _
  rw [hshape]
  omega

end CollatzFrontier

open CollatzFrontier

/-- The minimum of a nontrivial Syracuse cycle is at least `2011`. -/
theorem solution (m p : Nat) (hm : 0 < m) (hmne : m ≠ 1)
    (hmodd : Odd m) (hmin : ∀ i : Nat, m ≤ syracuseStep^[i] m) : 2011 ≤ m := by
  by_contra hcon
  have hlt : m < 2011 := by omega
  have hodd : m % 2 = 1 := by
    obtain ⟨k, hk⟩ := hmodd
    omega
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · omega
  · have h4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · have hstep := syr_step_lt_of_mod_four_eq_one (by omega) h4
      have hcon1 := hmin 1
      rw [Function.iterate_one] at hcon1
      omega
    · have hcert := syr_three_mod_four_descent m hlt (by omega) h4
      have hcon2 := hmin (syrIter m)
      omega

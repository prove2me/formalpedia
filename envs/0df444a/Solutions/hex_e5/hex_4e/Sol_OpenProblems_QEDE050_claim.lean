-- Prove2me | solution 1 for OpenProblems.QEDE050.claim
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-02T08:02:24.370547+00:00
-- url     : https://prove2.me/submissions/67932ff7-ddd1-4a9d-8882-82d88185cdb0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_16.hex_f3.Def_QED_E050
import Theorems.hex_60.hex_52.Thm_Antihydra_cumulative_odd_never_more_than_twice_even

set_option autoImplicit false

open OpenProblems.QEDE050

/-- Reduce the QED-E050 "Antihydra never halts" claim to the platform theorem
`Antihydra.cumulative_odd_never_more_than_twice_even`. The two statements are
the same conjecture in two languages: the Antihydra theorem uses a running
counter `b` that is `+2` on an even step and `-1` on an odd step, while the
QED-E050 claim uses the cumulative counts `E n`, `O n`. The bridge is
`b n = 2·E n − O n`, which satisfies exactly the counter recurrence. -/
theorem solution : OpenProblems.QEDE050.Claim := by
  let b : ℕ → ℤ := fun n => 2 * (E n : ℤ) - (O n : ℤ)

  have ha_ini : a 0 = 8 := rfl
  have ha_rec : ∀ n, a (n + 1) = (3 * a n) / 2 := by
    intro n
    rfl

  -- E counts even terms in `range n`; appending `a n` bumps E iff `a n` is even.
  have hE : ∀ n, E (n + 1) = if Even (a n) then E n + 1 else E n := by
    intro n
    rw [E, E, Finset.range_add_one, Finset.filter_insert]
    by_cases h : Even (a n)
    · simp [h]
    · simp [h]

  -- O counts odd terms in `range n`; appending `a n` bumps O iff `a n` is odd.
  have hO : ∀ n, O (n + 1) = if Even (a n) then O n else O n + 1 := by
    intro n
    rw [O, O, Finset.range_add_one, Finset.filter_insert]
    by_cases h : Even (a n)
    · simp [h]
    · simp [h]

  have hb_ini : b 0 = 0 := by
    simp [b, E, O]

  have hb_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1 := by
    intro n
    dsimp [b]
    rw [hE n, hO n]
    by_cases h : Even (a n)
    · have hmod : a n % 2 = 0 := (Nat.even_iff).1 h
      simp [h, hmod]
      ring
    · have hmod : a n % 2 ≠ 0 := by
        intro hm
        exact h ((Nat.even_iff).2 hm)
      simp [h, hmod]
      ring

  have hb_nonneg : ∀ n, b n ≥ 0 :=
    Antihydra.cumulative_odd_never_more_than_twice_even a b ha_ini ha_rec hb_ini hb_rec

  intro n
  have h := hb_nonneg n
  dsimp [b] at h
  omega

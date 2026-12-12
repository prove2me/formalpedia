-- Prove2me | solution 1 for ShiftedSemigroupCore.zero_sum_quadratic_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:16:35.03181+00:00
-- url     : https://prove2.me/submissions/d50b3f4f-9f2f-4056-91b3-35641080dbdf

import Mathlib
import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution (c x : Nat) (hc : 3 ≤ c)
    (hx : (c - 2) * (c - 1) ≤ x) : (c - 1) * (c - 1) < x + c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  have h1 : 3 + k - 2 = k + 1 := by omega
  have h2 : 3 + k - 1 = k + 2 := by omega
  rw [h1, h2] at hx
  rw [h2]
  nlinarith

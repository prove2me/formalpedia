-- Prove2me | solution 2 for ShiftedSemigroupCore.zero_sum_quadratic_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:02:56.303962+00:00
-- url     : https://prove2.me/submissions/ff928c14-4452-4724-98c7-cd9ce747c779

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution (c x : Nat) (hc : 3 ≤ c)
    (hx : (c - 2) * (c - 1) ≤ x) : (c - 1) * (c - 1) < x + c := by
  have h1 : (c - 1) * (c - 1) = (c - 2) * (c - 1) + (c - 1) := by
    have h := Nat.add_mul (c - 2) 1 (c - 1)
    have h2 : c - 2 + 1 = c - 1 := by omega
    rw [h2, Nat.one_mul] at h
    exact h
  omega

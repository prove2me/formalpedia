-- Prove2me | solution 1 for TwistedTorusDoubleLoopCore.dvd_one_of_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:37:17.552866+00:00
-- url     : https://prove2.me/submissions/3ddd8650-975d-41cf-990c-2b75161505a0

import Definitions.hex_57.hex_29.Def_TwistedTorusDoubleLoopCore_84ERQW

open TwistedTorusDoubleLoopCore

theorem solution {d a k : Nat} (h1 : d ∣ a) (h2 : d ∣ a * k - 1)
    (hpos : 1 ≤ a * k) : d = 1 := by
  have hmul : d ∣ a * k := Nat.dvd_trans h1 (Nat.dvd_mul_right a k)
  have hdiff : d ∣ a * k - (a * k - 1) := Nat.dvd_sub hmul h2
  have hone : a * k - (a * k - 1) = 1 := by omega
  rw [hone] at hdiff
  exact Nat.eq_one_of_dvd_one hdiff

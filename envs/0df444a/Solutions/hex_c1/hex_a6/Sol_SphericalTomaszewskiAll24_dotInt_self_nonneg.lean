-- Prove2me | solution 1 for SphericalTomaszewskiAll24.dotInt_self_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:48:17.53136+00:00
-- url     : https://prove2.me/submissions/b2a18d76-dfde-4c11-9876-6190e71641b9

import Mathlib
import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ
open SphericalTomaszewskiAll24

theorem solution : ∀ (xs : List Int), 0 ≤ dotInt xs xs := by
  intro xs
  induction xs with
  | nil => simp [dotInt]
  | cons x xs ih => simp only [dotInt]; nlinarith [mul_self_nonneg x]

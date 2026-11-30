-- Prove2me | solution 1 for Scott1980.Neighborhood.myFirstBit_le
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:10:05.09488+00:00
-- url     : https://prove2.me/submissions/cd98ae76-ba28-40cd-ac7d-ef9ec8c7c42f

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem solution (m N : ℕ) : myFirstBit m N ≤ N := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ i ih =>
    change selectFn (isZero (i - myFirstBit m i))
        (selectFn (myTestBit m i) i (i + 1)) (myFirstBit m i) ≤ i + 1
    have htb : myTestBit m i = 0 ∨ myTestBit m i = 1 := by unfold myTestBit; omega
    have hiz : isZero (i - myFirstBit m i) = 0 ∨ isZero (i - myFirstBit m i) = 1 := by
      unfold isZero; omega
    rcases hiz with h1 | h1 <;> rcases htb with h2 | h2 <;> simp [h1, h2] <;> omega

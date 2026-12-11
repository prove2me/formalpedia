-- Prove2me | solution 1 for NonPerronKyFan.k2_parity_no_unit_row_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:36:18.617765+00:00
-- url     : https://prove2.me/submissions/ecee5983-cd8e-4139-9277-815f34cfaae7

import Mathlib
import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem solution (a b : Int)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a + b ≠ 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

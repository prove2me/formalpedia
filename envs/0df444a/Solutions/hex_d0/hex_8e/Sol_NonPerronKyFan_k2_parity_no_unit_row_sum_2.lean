-- Prove2me | solution 2 for NonPerronKyFan.k2_parity_no_unit_row_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:36:50.296861+00:00
-- url     : https://prove2.me/submissions/65358b8a-bff1-45d8-b5a4-443af17ee82d

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem solution (a b : Int)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a + b ≠ 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

-- Prove2me | Theorems.hex_21.hex_22.Thm_Mendonca2026_zigzag_values
-- name    : Mendonca2026.zigzag_values
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:43:33.345642+00:00
-- url     : https://prove2.me/theorems/2122db03-b18b-5dbc-9f8a-73aa382c2e4b
-- title:
--   The Euler zigzag numbers E_0..E_6 are 1, 1, 1, 2, 5, 16, 61
-- statement:
--   Counting alternating permutations gives zigzag 0..6 = 1, 1, 1, 2, 5, 16, 61.
-- source:
--   J. R. G. Mendonça, Euler zigzag numbers in symmetry-reduced min-plus evaluation trees, arXiv:2612.25142 (2026), Section 3 (Euler numbers)

import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
import Mathlib

namespace Mendonca2026

theorem zigzag_values :
    zigzag 0 = 1 ∧ zigzag 1 = 1 ∧ zigzag 2 = 1 ∧ zigzag 3 = 2 ∧ zigzag 4 = 5 ∧ zigzag 5 = 16 ∧
      zigzag 6 = 61 := by
  sorry

end Mendonca2026

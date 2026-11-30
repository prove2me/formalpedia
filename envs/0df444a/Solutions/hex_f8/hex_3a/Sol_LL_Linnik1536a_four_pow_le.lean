-- Prove2me | solution 1 for LL_Linnik1536a.four_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-27T21:47:16.193257+00:00
-- url     : https://prove2.me/submissions/4c5b1181-5dad-40b4-8655-384fa4da4c98

import Mathlib
import Definitions.hex_7c.hex_6f.Def_LL_Linnik1536a_Gpow
import Definitions.hex_96.hex_97.Def_LL_Linnik1536a_Spow
import Definitions.hex_46.hex_db.Def_LL_Linnik1536a_EL
import Definitions.hex_30.hex_6a.Def_LL_Linnik1536a_devSet
open Real MeasureTheory Finset

theorem solution (j : ℕ) : (4 : ℝ) ^ j ≤ (2 * j + 1) * Nat.centralBinom j := by
  exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_central_binom j

-- Prove2me | solution 1 for IntegralResistanceCore.resistance_entry_mod_two
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:12:05.711177+00:00
-- url     : https://prove2.me/submissions/6dc8f121-9fcb-4f48-b07c-94b71266bcfd

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore
theorem solution (a b x : Nat) (h : 2 * x ≤ a + b) :
    (a + b - 2 * x) % 2 = (a + b) % 2 := by
  omega

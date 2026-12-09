-- Prove2me | solution 2 for IntegralResistanceCore.resistance_entry_mod_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:12:32.334176+00:00
-- url     : https://prove2.me/submissions/e5e83ddf-b8b7-4ab8-9c3a-ff17ba1e3ea9

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem solution (a b x : Nat) (h : 2 * x ≤ a + b) :
    (a + b - 2 * x) % 2 = (a + b) % 2 := by
  omega

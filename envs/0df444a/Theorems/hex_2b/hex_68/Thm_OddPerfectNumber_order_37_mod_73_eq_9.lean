-- Prove2me | Theorems.hex_2b.hex_68.Thm_OddPerfectNumber_order_37_mod_73_eq_9
-- name    : OddPerfectNumber.order_37_mod_73_eq_9
-- status  : Proved
-- author  : @WillR
-- created : 2026-09-15T06:50:51.558858+00:00
-- url     : https://prove2.me/theorems/2b6883fb-1e1a-4143-a501-c05afee728ed
-- title:
--   The q3=29 D=37 source order
-- statement:
--   The multiplicative order of 37 modulo 73 is exactly 9.
-- source:
--   Exact order certificate for the unique odd-order q4=37 source in the D=37, p=73 branch.

import Mathlib

namespace OddPerfectNumber

theorem order_37_mod_73_eq_9 : orderOf (37 : ZMod 73) = 9 := by
  sorry

end OddPerfectNumber

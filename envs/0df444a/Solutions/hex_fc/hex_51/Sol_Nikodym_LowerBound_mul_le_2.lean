-- Prove2me | solution 2 for Nikodym.LowerBound.mul_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:51:26.09474+00:00
-- url     : https://prove2.me/submissions/672e7bd3-a5e8-4e27-9648-388f5a923cca

import Mathlib
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity
set_option autoImplicit true
open Nikodym Nikodym.LowerBound

theorem solution (a M L : ℕ) :
    (a * M / L + 1) * L ≤ a * M + L := by
  rw [add_mul, one_mul]
  have := Nat.div_mul_le_self (a * M) L
  omega


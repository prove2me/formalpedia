-- Prove2me | solution 1 for BSDDeuring.a_p_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:05:14.239501+00:00
-- url     : https://prove2.me/submissions/5e49324c-cd50-4b10-90d7-313ad391d915

import Mathlib.Tactic
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Definitions.hex_86.hex_24.Def_BSDTwist
import Definitions.hex_d9.hex_e0.Def_BSDDeuring
import Theorems.hex_99.hex_ee.Thm_BSDDeuring_sum_quadraticChar_comp_eq_zero_of_odd
import Theorems.hex_45.hex_93.Thm_BSDDeuring_quadraticChar_neg_one_of_three_mod_four

set_option autoImplicit true
open BSDDeuring
variable (p : ℕ) [Fact p.Prime]
namespace BSDDeuring
theorem _root_.solution (n : ℤ) (hp : p % 4 = 3) : BSDTwist.a_p n p = 0 := by
  rw [BSDTwist.a_p,
    sum_quadraticChar_comp_eq_zero_of_odd (quadraticChar_neg_one_of_three_mod_four p hp)
      fun x => by ring,
    neg_zero]
end BSDDeuring

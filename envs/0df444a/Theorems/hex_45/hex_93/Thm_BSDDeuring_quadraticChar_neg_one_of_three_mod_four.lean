-- Prove2me | Theorems.hex_45.hex_93.Thm_BSDDeuring_quadraticChar_neg_one_of_three_mod_four
-- name    : BSDDeuring.quadraticChar_neg_one_of_three_mod_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:34.485381+00:00
-- url     : https://prove2.me/theorems/45931f0d-6857-55be-9fa3-038c7cda37a2
-- title:
--   BSDDeuring: quadratic Char neg one of three mod four
-- statement:
--   The BSDDeuring construction uses the quadratic Char neg one of three mod four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDDeuring.lean#L61-L64
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDDeuring.lean#L61-L64

import Mathlib.Tactic
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Definitions.hex_86.hex_24.Def_BSDTwist
import Definitions.hex_d9.hex_e0.Def_BSDDeuring
set_option autoImplicit true
open BSDDeuring
variable (p : ℕ) [Fact p.Prime]

theorem BSDDeuring.quadraticChar_neg_one_of_three_mod_four (hp : p % 4 = 3) :
    quadraticChar (ZMod p) (-1) = -1 := by sorry

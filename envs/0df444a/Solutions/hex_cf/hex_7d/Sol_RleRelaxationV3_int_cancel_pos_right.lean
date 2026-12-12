-- Prove2me | solution 1 for RleRelaxationV3.int_cancel_pos_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:57:21.45401+00:00
-- url     : https://prove2.me/submissions/993744a7-51db-4440-a609-c90aead7b7af

import Mathlib.Tactic.Ring
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith
import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (a c : Int) (hc : 0 < c) (h : a * c = 0) : a = 0 := by
  rcases mul_eq_zero.mp h with h | h
  · exact h
  · omega

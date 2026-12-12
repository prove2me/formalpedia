-- Prove2me | solution 1 for RleRelaxationV3.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:57:23.155126+00:00
-- url     : https://prove2.me/submissions/eac39da9-1312-4043-81f0-b536c95beed1

import Mathlib.Tactic.Ring
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith
import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (a : Int) : 0 ≤ a * a := by nlinarith [sq_nonneg a]

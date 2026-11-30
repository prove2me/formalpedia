-- Prove2me | Theorems.hex_06.hex_34.Thm_Nikodym_Scaffold_D_zero
-- name    : Nikodym.Scaffold.D_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:51:48.743193+00:00
-- url     : https://prove2.me/theorems/0634493e-bfbd-55ae-9f26-a0ddb192f961
-- title:
--   Scaffold: D zero
-- statement:
--   Blueprint D01: `D Q 0 = 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L109-L112
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L109-L112

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}

theorem Nikodym.Scaffold.D_zero (Q : Fin (k + 1) → ℕ) : D Q 0 = 1 := by sorry

-- Prove2me | Theorems.hex_00.hex_7a.Thm_Nikodym_Scaffold_D_pos
-- name    : Nikodym.Scaffold.D_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:03:09.594167+00:00
-- url     : https://prove2.me/theorems/007ad81c-99a2-5018-b816-c88e3938c40e
-- title:
--   Scaffold: D pos
-- statement:
--   Blueprint D01: `D Q i > 0` when all radices are `≥ 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L160-L161
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L160-L161

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}

theorem Nikodym.Scaffold.D_pos (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i) (i : Fin k) : 0 < D Q i := by sorry

-- Prove2me | Theorems.hex_11.hex_60.Thm_Nikodym_Scaffold_D_le_D
-- name    : Nikodym.Scaffold.D_le_D
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:17.301358+00:00
-- url     : https://prove2.me/theorems/11606c92-2622-4889-85db-ba02fc70b778
-- title:
--   Scaffold: D le D
-- statement:
--   Blueprint D01: `D` is monotone when all radices are `≥ 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L168-L170
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L168-L170

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}

theorem Nikodym.Scaffold.D_le_D (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i) {i j : Fin k} (hij : i ≤ j) :
    D Q i ≤ D Q j := by sorry

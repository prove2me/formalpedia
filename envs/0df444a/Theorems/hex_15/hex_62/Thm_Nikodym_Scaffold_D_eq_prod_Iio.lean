-- Prove2me | Theorems.hex_15.hex_62.Thm_Nikodym_Scaffold_D_eq_prod_Iio
-- name    : Nikodym.Scaffold.D_eq_prod_Iio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:21.068956+00:00
-- url     : https://prove2.me/theorems/15625977-c11b-4246-9b8d-1fb0e9eb5770
-- title:
--   Scaffold: D eq prod Iio
-- statement:
--   Blueprint D01: `D` as a product over `Finset.Iio`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L98-L102
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L98-L102

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}

theorem Nikodym.Scaffold.D_eq_prod_Iio (Q : Fin k → ℕ) (i : Fin k) : D Q i = ∏ j ∈ Finset.Iio i, Q j := by sorry

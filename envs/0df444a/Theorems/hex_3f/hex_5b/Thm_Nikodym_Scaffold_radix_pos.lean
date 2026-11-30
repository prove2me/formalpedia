-- Prove2me | Theorems.hex_3f.hex_5b.Thm_Nikodym_Scaffold_radix_pos
-- name    : Nikodym.Scaffold.radix_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:57:44.939362+00:00
-- url     : https://prove2.me/theorems/3f5b77e5-eb4a-552d-83df-4f9b6693010b
-- title:
--   Scaffold: radix pos
-- statement:
--   Blueprint C02: all radices are `≥ 1` when `q ≥ 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L122-L123
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L122-L123

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {n q k : ℕ}

theorem Nikodym.Scaffold.radix_pos (hq : 1 ≤ q) (i : Fin k) : 1 ≤ radix n q k i := by sorry

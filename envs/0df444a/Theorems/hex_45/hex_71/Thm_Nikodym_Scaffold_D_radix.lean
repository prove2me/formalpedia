-- Prove2me | Theorems.hex_45.hex_71.Thm_Nikodym_Scaffold_D_radix
-- name    : Nikodym.Scaffold.D_radix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:41:55.907316+00:00
-- url     : https://prove2.me/theorems/457121fc-c025-58a4-af9f-0358a746c3bf
-- title:
--   Scaffold: D radix
-- statement:
--   Blueprint C02: the bridge between the mixed-radix weights of D01 and the products of Q01:
--   `D (radix n q k) i = Params.D n q (i + 1)` (both are `∏_{j=1}^{i} Q_j`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L127-L131
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L127-L131

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {n q k : ℕ}

theorem Nikodym.Scaffold.D_radix (i : Fin k) : D (radix n q k) i = Params.D n q (i.val + 1) := by sorry

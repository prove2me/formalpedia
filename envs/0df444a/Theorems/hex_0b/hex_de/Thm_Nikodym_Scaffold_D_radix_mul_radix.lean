-- Prove2me | Theorems.hex_0b.hex_de.Thm_Nikodym_Scaffold_D_radix_mul_radix
-- name    : Nikodym.Scaffold.D_radix_mul_radix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:58:02.542964+00:00
-- url     : https://prove2.me/theorems/0bde076e-c7f9-5351-9cd3-ee46ddf84dc0
-- title:
--   Scaffold: D radix mul radix
-- statement:
--   Blueprint C02: `D (radix n q k) j * Q_{j+1} = Params.D n q (j + 2)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L134-L136
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L134-L136

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {n q k : ℕ}

theorem Nikodym.Scaffold.D_radix_mul_radix (i : Fin k) :
    D (radix n q k) i * radix n q k i = Params.D n q (i.val + 2) := by sorry

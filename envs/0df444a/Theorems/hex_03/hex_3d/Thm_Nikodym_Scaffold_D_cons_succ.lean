-- Prove2me | Theorems.hex_03.hex_3d.Thm_Nikodym_Scaffold_D_cons_succ
-- name    : Nikodym.Scaffold.D_cons_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:52:14.051799+00:00
-- url     : https://prove2.me/theorems/033d29bc-2650-5985-9875-290f599d6613
-- title:
--   Scaffold: D cons succ
-- statement:
--   Blueprint D01: `D (Fin.cons q Q) i.succ = q * D Q i`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L144-L146
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L144-L146

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}

theorem Nikodym.Scaffold.D_cons_succ (q : ℕ) (Q : Fin k → ℕ) (i : Fin k) :
    D (Fin.cons q Q) i.succ = q * D Q i := by sorry

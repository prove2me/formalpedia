-- Prove2me | Theorems.hex_07.hex_e1.Thm_Nikodym_odd_nth_prime
-- name    : Nikodym.odd_nth_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:36.648049+00:00
-- url     : https://prove2.me/theorems/07e1e052-7854-5b40-b139-4a8af90fd458
-- title:
--   Nikodym: odd nth prime
-- statement:
--   Blueprint M01: the `n`th prime is odd for `n ≥ 1` (index `0` is `2`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Arith.lean#L69-L75
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Arith.lean#L69-L75

import Mathlib
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith
set_option autoImplicit true
open Nikodym
open Real

theorem Nikodym.odd_nth_prime {n : ℕ} (hn : 0 < n) : Odd (Nat.nth Nat.Prime n) := by sorry

-- Prove2me | Theorems.hex_22.hex_f7.Thm_Nikodym_rpow_gap
-- name    : Nikodym.rpow_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:12:01.817181+00:00
-- url     : https://prove2.me/theorems/22f77b60-03a9-5058-9c72-7a3b480df342
-- title:
--   Nikodym: rpow gap
-- statement:
--   Blueprint M01(c): if `1 ≤ q`, `s ≤ ε/2` and `q^{-ε/2} ≤ c`, then
--   `q^{a-ε} ≤ c · q^{a-s}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Arith.lean#L51-L58
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Arith.lean#L51-L58

import Mathlib
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith
set_option autoImplicit true
open Nikodym
open Real

theorem Nikodym.rpow_gap {q c ε a s : ℝ} (hq : 1 ≤ q) (hs : s ≤ ε / 2) (hc : q ^ (-(ε / 2)) ≤ c) :
    q ^ (a - ε) ≤ c * q ^ (a - s) := by sorry

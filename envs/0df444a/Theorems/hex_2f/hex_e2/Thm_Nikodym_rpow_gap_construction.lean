-- Prove2me | Theorems.hex_2f.hex_e2.Thm_Nikodym_rpow_gap_construction
-- name    : Nikodym.rpow_gap_construction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:00:47.467402+00:00
-- url     : https://prove2.me/theorems/2fe257c8-e5f3-53ba-8395-5849d0bae7e5
-- title:
--   Nikodym: rpow gap construction
-- statement:
--   Blueprint M01(c), specialised to the construction exponents: if `3h/n ≤ ε/2` and
--   `q^{-ε/2} ≤ c` with `1 ≤ q`, then `c · q^{h - 2^{1-h} - 3h/n} ≥ q^{h - 2^{1-h} - ε}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Arith.lean#L62-L66
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Arith.lean#L62-L66

import Mathlib
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith
set_option autoImplicit true
open Nikodym
open Real

theorem Nikodym.rpow_gap_construction {q c ε : ℝ} {h n : ℕ} (hq : 1 ≤ q)
    (hs : (3 * h : ℝ) / n ≤ ε / 2) (hc : q ^ (-(ε / 2)) ≤ c) :
    c * q ^ ((h : ℝ) - 2 ^ (1 - (h : ℝ)) - (3 * h : ℝ) / n) ≥
      q ^ ((h : ℝ) - 2 ^ (1 - (h : ℝ)) - ε) := by sorry

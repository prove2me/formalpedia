-- Prove2me | Theorems.hex_29.hex_2a.Thm_Nikodym_exists_rpow_neg_le
-- name    : Nikodym.exists_rpow_neg_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:49:32.045139+00:00
-- url     : https://prove2.me/theorems/292ae259-a023-59f5-927f-238472d4ad91
-- title:
--   Nikodym: exists rpow neg le
-- statement:
--   Blueprint M01(b): `q^{-ε/2} ≤ c` for all real `q` at least some natural `q₁`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Arith.lean#L35-L47
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Arith.lean#L35-L47

import Mathlib
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith
set_option autoImplicit true
open Nikodym
open Real

theorem Nikodym.exists_rpow_neg_le {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ q₁ : ℕ, ∀ q : ℝ, (q₁ : ℝ) ≤ q → q ^ (-(ε / 2)) ≤ c := by sorry

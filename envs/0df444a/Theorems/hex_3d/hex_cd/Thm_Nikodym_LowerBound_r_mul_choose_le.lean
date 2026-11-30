-- Prove2me | Theorems.hex_3d.hex_cd.Thm_Nikodym_LowerBound_r_mul_choose_le
-- name    : Nikodym.LowerBound.r_mul_choose_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:33:02.309793+00:00
-- url     : https://prove2.me/theorems/3dcdd03b-a333-449e-85b6-0d92cce8c972
-- title:
--   Lower Bound: r mul choose le
-- statement:
--   Blueprint C02: `r * Nat.choose (U + d) d ≤ (r + 4 * d ^ 2) * Nat.choose (T + d) d`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/BinomialGap.lean#L106-L223
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/BinomialGap.lean#L106-L223

import Mathlib
import Definitions.hex_ef.hex_31.Def_Nikodym_LowerBound_Arithmetic_BinomialGap
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset

theorem Nikodym.LowerBound.r_mul_choose_le {d q r : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) (hr : 8 * d ^ 2 ≤ r)
    (hrq : r ≤ q) :
    r * ((q * (r - 1) + d * (q - 1) + d).choose d) ≤
      (r + 4 * d ^ 2) * ((r * (q - 1) - 1 + d).choose d) := by sorry

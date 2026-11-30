-- Prove2me | Theorems.hex_11.hex_fd.Thm_Nikodym_LowerBound_r_le_of_le
-- name    : Nikodym.LowerBound.r_le_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:43:33.017148+00:00
-- url     : https://prove2.me/theorems/11fddc5a-afb4-5fd3-af6b-033c1b47054d
-- title:
--   Lower Bound: r le of le
-- statement:
--   Blueprint C05: if `(a + 1) * M ≤ q * L`, then `r ≤ q`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/Multiplicity.lean#L46-L50
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/Multiplicity.lean#L46-L50

import Mathlib
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity
set_option autoImplicit true
open Nikodym Nikodym.LowerBound

theorem Nikodym.LowerBound.r_le_of_le (a M L q : ℕ) (hL : 0 < L) (hM : 0 < M)
    (hq : (a + 1) * M ≤ q * L) :
    a * M / L + 1 ≤ q := by sorry

-- Prove2me | Theorems.hex_0c.hex_cb.Thm_Nikodym_LowerBound_T_le_U
-- name    : Nikodym.LowerBound.T_le_U
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:38:46.905716+00:00
-- url     : https://prove2.me/theorems/0ccbd881-624d-5b28-85f9-4d942c2f6f98
-- title:
--   Lower Bound: T le U
-- statement:
--   Blueprint C02: `T ≤ U`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/BinomialGap.lean#L65-L78
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/BinomialGap.lean#L65-L78

import Mathlib
import Definitions.hex_ef.hex_31.Def_Nikodym_LowerBound_Arithmetic_BinomialGap
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset

theorem Nikodym.LowerBound.T_le_U {d q r : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) (hr : 8 * d ^ 2 ≤ r) :
    r * (q - 1) - 1 ≤ q * (r - 1) + d * (q - 1) := by sorry

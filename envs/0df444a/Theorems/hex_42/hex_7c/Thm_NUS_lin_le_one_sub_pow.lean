-- Prove2me | Theorems.hex_42.hex_7c.Thm_NUS_lin_le_one_sub_pow
-- name    : NUS.lin_le_one_sub_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:48:16.740823+00:00
-- url     : https://prove2.me/theorems/427c71f9-2549-4674-98b5-d7f753edd9b2
-- title:
--   NUS: lin le one sub pow
-- statement:
--   If `θ d ≤ 1` then `1 - (1-θ)^d ≥ θd/2`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L427-L435
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L427-L435

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u

theorem NUS.lin_le_one_sub_pow {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {d : ℕ}
    (hd : θ * d ≤ 1) : θ * d / 2 ≤ 1 - (1 - θ) ^ d := by sorry

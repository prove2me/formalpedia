-- Prove2me | Theorems.hex_26.hex_5a.Thm_Nikodym_LowerBound_mem_exponentsLE
-- name    : Nikodym.LowerBound.mem_exponentsLE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:38:39.268647+00:00
-- url     : https://prove2.me/theorems/265ad488-9a0b-5473-8fd4-c1557b680f4f
-- title:
--   Lower Bound: mem exponents LE
-- statement:
--   Blueprint F01: membership in `exponentsLE d t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L48-L55
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L48-L55

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.mem_exponentsLE {t : ℕ} {α : Fin d →₀ ℕ} : α ∈ exponentsLE d t ↔ α.degree ≤ t := by sorry

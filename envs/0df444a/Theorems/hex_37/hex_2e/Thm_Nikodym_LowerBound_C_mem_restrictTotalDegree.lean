-- Prove2me | Theorems.hex_37.hex_2e.Thm_Nikodym_LowerBound_C_mem_restrictTotalDegree
-- name    : Nikodym.LowerBound.C_mem_restrictTotalDegree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:44:18.350957+00:00
-- url     : https://prove2.me/theorems/372e45e5-feae-5684-9c08-0e2360b897a7
-- title:
--   Lower Bound: C mem restrict Total Degree
-- statement:
--   Blueprint F01: constants lie in every `P_{d,≤t}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L143-L146
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L143-L146

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.C_mem_restrictTotalDegree (t : ℕ) (a : K) :
    (C a : MvPolynomial (Fin d) K) ∈ restrictTotalDegree (Fin d) K t := by sorry

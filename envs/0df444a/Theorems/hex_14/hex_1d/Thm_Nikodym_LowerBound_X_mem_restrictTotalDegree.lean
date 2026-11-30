-- Prove2me | Theorems.hex_14.hex_1d.Thm_Nikodym_LowerBound_X_mem_restrictTotalDegree
-- name    : Nikodym.LowerBound.X_mem_restrictTotalDegree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:32.610666+00:00
-- url     : https://prove2.me/theorems/141d16d7-635b-577b-ad2a-711168682cea
-- title:
--   Lower Bound: X mem restrict Total Degree
-- statement:
--   Blueprint F01: the variables lie in `P_{d,≤t}` as soon as `1 ≤ t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L154-L157
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L154-L157

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.X_mem_restrictTotalDegree {t : ℕ} (ht : 1 ≤ t) (i : Fin d) :
    (X i : MvPolynomial (Fin d) K) ∈ restrictTotalDegree (Fin d) K t := by sorry

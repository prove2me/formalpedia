-- Prove2me | Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff
-- name    : Nikodym.LowerBound.mem_restrictTotalDegree_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:38:39.705177+00:00
-- url     : https://prove2.me/theorems/2bfae2e5-e9a9-520e-991c-22f04db444b1
-- title:
--   Lower Bound: mem restrict Total Degree iff
-- statement:
--   Blueprint F01: `f ∈ P_{d,≤t}` iff `f.totalDegree ≤ t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L86-L88
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L86-L88

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.mem_restrictTotalDegree_iff {t : ℕ} {f : MvPolynomial (Fin d) K} :
    f ∈ restrictTotalDegree (Fin d) K t ↔ f.totalDegree ≤ t := by sorry

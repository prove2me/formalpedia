-- Prove2me | Theorems.hex_2d.hex_ee.Thm_Nikodym_LowerBound_finite_minimalPrimes
-- name    : Nikodym.LowerBound.finite_minimalPrimes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:22:20.962369+00:00
-- url     : https://prove2.me/theorems/2deecebb-261c-5ce4-9dbc-8a8e123f2ebe
-- title:
--   Lower Bound: finite minimal Primes
-- statement:
--   Blueprint A01 (6): an ideal of the polynomial ring has finitely many minimal primes.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L371-L372
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L371-L372

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
omit [I.IsPrime]

theorem Nikodym.LowerBound.finite_minimalPrimes : I.minimalPrimes.Finite := by sorry

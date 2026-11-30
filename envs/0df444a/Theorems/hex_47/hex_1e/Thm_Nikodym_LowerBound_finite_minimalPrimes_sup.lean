-- Prove2me | Theorems.hex_47.hex_1e.Thm_Nikodym_LowerBound_finite_minimalPrimes_sup
-- name    : Nikodym.LowerBound.finite_minimalPrimes_sup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:34:25.221073+00:00
-- url     : https://prove2.me/theorems/471eacfc-85f8-50cf-b988-6dfb8b3676e8
-- title:
--   Lower Bound: finite minimal Primes sup
-- statement:
--   Blueprint A01 (6): `I + (g)` has finitely many minimal primes.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L376-L378
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L376-L378

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
omit [I.IsPrime]

theorem Nikodym.LowerBound.finite_minimalPrimes_sup (g : MvPolynomial (Fin d) K) :
    (I ⊔ Ideal.span {g}).minimalPrimes.Finite := by sorry

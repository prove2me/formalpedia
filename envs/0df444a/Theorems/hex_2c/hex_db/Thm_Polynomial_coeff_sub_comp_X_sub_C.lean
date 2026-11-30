-- Prove2me | Theorems.hex_2c.hex_db.Thm_Polynomial_coeff_sub_comp_X_sub_C
-- name    : Polynomial.coeff_sub_comp_X_sub_C
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:25:05.217231+00:00
-- url     : https://prove2.me/theorems/2cdb64c5-825c-5b61-8e7d-74f98b871e2b
-- title:
--   Polynomial: coeff sub comp X sub C
-- statement:
--   Blueprint A04′ (polynomial lemmas): for `natDegree p ≤ n + 1`, the coefficient of `X ^ n` in
--   `p - p.comp (X - C e)` is `(n + 1) * e * p.coeff (n + 1)`: only the top term
--   `p.coeff (n + 1) * X ^ (n + 1)` contributes, through the binomial expansion of
--   `(X - e) ^ (n + 1)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L130-L152
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L130-L152

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
set_option autoImplicit true
open Polynomial
open Filter

theorem Polynomial.coeff_sub_comp_X_sub_C {p : ℚ[X]} {n : ℕ} (hp : p.natDegree ≤ n + 1) (e : ℚ) :
    (p - p.comp (X - C e)).coeff n = (n + 1) * e * p.coeff (n + 1) := by sorry

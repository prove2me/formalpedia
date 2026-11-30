-- Prove2me | Theorems.hex_37.hex_e4.Thm_P2M_Polynomial_coeff_X_sub_C_pow__d0a7a71de5e6
-- name    : P2M_Polynomial_coeff_X_sub_C_pow__d0a7a71de5e6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:39.105422+00:00
-- url     : https://prove2.me/theorems/37e44eff-ee86-573d-8df6-0f852f041ca4
-- title:
--   P2 M Polynomial coeff X sub C pow  d0a7a71de5e6: P2 M Polynomial coeff X sub C pow  d0a7a71de5e6
-- statement:
--   Blueprint A04′ (polynomial lemmas): the coefficient of `X ^ n` in `(X - C e) ^ i`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L122-L124
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L122-L124

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
set_option autoImplicit true
open Polynomial
open Filter

theorem P2M_Polynomial_coeff_X_sub_C_pow__d0a7a71de5e6 {R : Type*} [CommRing R] (e : R) (i n : ℕ) :
    ((X - C e) ^ i).coeff n = (-e) ^ (i - n) * (i.choose n : R) := by sorry

alias «Polynomial».«coeff_X_sub_C_pow'» := P2M_Polynomial_coeff_X_sub_C_pow__d0a7a71de5e6

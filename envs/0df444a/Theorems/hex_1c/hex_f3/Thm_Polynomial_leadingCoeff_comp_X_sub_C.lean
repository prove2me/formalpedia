-- Prove2me | Theorems.hex_1c.hex_f3.Thm_Polynomial_leadingCoeff_comp_X_sub_C
-- name    : Polynomial.leadingCoeff_comp_X_sub_C
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:27:22.553747+00:00
-- url     : https://prove2.me/theorems/1cf3b114-09da-577e-a35b-a4cad9416363
-- title:
--   Polynomial: leading Coeff comp X sub C
-- statement:
--   Blueprint A04′ (polynomial lemmas): shifting the variable preserves the leading coefficient.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L114-L117
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L114-L117

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
set_option autoImplicit true
open Polynomial
open Filter
variable {R : Type*} [CommRing R]
variable [IsDomain R]

theorem Polynomial.leadingCoeff_comp_X_sub_C (p : R[X]) (e : R) :
    (p.comp (X - C e)).leadingCoeff = p.leadingCoeff := by sorry
